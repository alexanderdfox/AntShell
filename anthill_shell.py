#!/usr/bin/env python3
"""Interactive Python shell shaped like the anthill in ``anthill.usdc``.

The banner is rendered from the actual radial profile of the volcano mesh in
``anthill.usdc`` (truncated cone, base radius ~0.14, height ~0.09, crater
radius ~0.054). Drop into a Python REPL with an anthill-themed namespace:

    $ python3 anthill_shell.py

Type ``help_anthill()`` once inside for a list of resident ants and tools.
"""
from __future__ import annotations

import argparse
import atexit
import code
import itertools
import json
import math
import os
import queue
import random
import readline  # noqa: F401  (enables arrow keys / history in input())
import rlcompleter
import socket
import struct
import sys
import tempfile
import threading
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, Sequence


ANTHILL_USDC = Path(__file__).resolve().parent / "anthill.usdc"


# ----------------------------------------------------------------------------
# Shape profile
# ----------------------------------------------------------------------------

# Sampled (height, max_radius) pairs extracted from anthill.usdc:
#   /root/volcano_001/volcano_001 (Mesh, 69944 points)
# Y range: 0.0005 -> 0.0916, X/Z range: -0.1396 -> 0.1396.
# Stored bottom-to-top so index 0 is the base.
_PROFILE: tuple[tuple[float, float], ...] = (
    (0.0005, 0.1405),
    (0.0036, 0.1363),
    (0.0068, 0.1320),
    (0.0099, 0.1267),
    (0.0130, 0.1227),
    (0.0162, 0.1186),
    (0.0193, 0.1145),
    (0.0225, 0.1107),
    (0.0256, 0.1068),
    (0.0287, 0.1023),
    (0.0319, 0.0988),
    (0.0350, 0.0952),
    (0.0382, 0.0918),
    (0.0413, 0.0886),
    (0.0445, 0.0853),
    (0.0476, 0.0816),
    (0.0507, 0.0786),
    (0.0539, 0.0758),
    (0.0570, 0.0732),
    (0.0602, 0.0707),
    (0.0633, 0.0683),
    (0.0664, 0.0655),
    (0.0696, 0.0634),
    (0.0727, 0.0615),
    (0.0759, 0.0596),
    (0.0790, 0.0581),
    (0.0822, 0.0567),
    (0.0853, 0.0550),
    (0.0884, 0.0543),
)


def _try_live_profile() -> tuple[tuple[float, float], ...] | None:
    """If pxr + the .usdc are available, sample a fresh profile from the mesh."""
    try:
        from pxr import Usd, UsdGeom  # type: ignore
        import numpy as np
    except Exception:
        return None
    if not ANTHILL_USDC.exists():
        return None
    try:
        stage = Usd.Stage.Open(str(ANTHILL_USDC))
        mesh = UsdGeom.Mesh(stage.GetPrimAtPath("/root/volcano_001/volcano_001"))
        pts = np.asarray(mesh.GetPointsAttr().Get())
        ys = pts[:, 1]
        rs = np.hypot(pts[:, 0], pts[:, 2])
        bins = np.linspace(ys.min(), ys.max(), 30)
        out: list[tuple[float, float]] = []
        for i in range(len(bins) - 1):
            mask = (ys >= bins[i]) & (ys < bins[i + 1])
            if mask.any():
                out.append((float(bins[i]), float(rs[mask].max())))
        return tuple(out) if out else None
    except Exception:
        return None


def render_anthill(
    width: int = 64,
    rows: int = 14,
    profile: Sequence[tuple[float, float]] | None = None,
) -> str:
    """Render a left-right symmetric ASCII anthill from the radial profile."""
    prof = list(profile) if profile is not None else list(_PROFILE)
    if not prof:
        return ""
    ys = [y for y, _ in prof]
    rs = [r for _, r in prof]
    y_min, y_max = min(ys), max(ys)
    r_max = max(rs)

    half_w = (width - 1) // 2
    lines: list[str] = []

    # Pre-compute half-radius (in columns) for each row, top -> bottom.
    row_half: list[int] = []
    for row in range(rows):
        t = 1.0 - row / max(rows - 1, 1)  # 1.0 at top row, 0.0 at base
        target_y = y_min + t * (y_max - y_min)
        r = _interp(prof, target_y)
        row_half.append(max(int(round(r / r_max * half_w)), 0))

    for row, h in enumerate(row_half):
        pad = " " * (half_w - h)
        if row == 0:
            # Truncated top: crater rim broken by an opening in the middle.
            opening = max(h - 1, 1)
            rim = "_" * max(h - opening, 1)
            line = pad + rim + " " * opening + "_" + " " * opening + rim + pad
        elif row == 1 and rows > 2:
            # Crater floor: walls dip down with the rim at the sides.
            inner = max(h - 2, 1)
            line = pad + "/" + " " * inner + "\\_/" + " " * inner + "\\" + pad
        else:
            fill_char = _row_char(row, rows)
            interior_w = max(2 * h - 1, 0)
            interior = fill_char * interior_w
            if row == rows - 1:
                # Base row: flatten the corners onto the ground.
                line = pad + "/" + interior + "\\" + pad
            else:
                line = pad + "/" + interior + "\\" + pad
        lines.append(line)

    lines.append("~" * width)
    return "\n".join(lines)


def _interp(profile: Sequence[tuple[float, float]], y: float) -> float:
    ys = [p[0] for p in profile]
    rs = [p[1] for p in profile]
    if y <= ys[0]:
        return rs[0]
    if y >= ys[-1]:
        return rs[-1]
    for i in range(len(ys) - 1):
        if ys[i] <= y <= ys[i + 1]:
            f = (y - ys[i]) / (ys[i + 1] - ys[i])
            return rs[i] * (1 - f) + rs[i + 1] * f
    return rs[-1]


def _row_char(row: int, rows: int) -> str:
    """Different texture chars for top/middle/bottom of the mound."""
    t = row / max(rows - 1, 1)
    if t < 0.33:
        return "."
    if t < 0.66:
        return ":"
    return "#"


# ----------------------------------------------------------------------------
# Holes: bidirectional Unix-socket I/O ports drilled through the anthill
# ----------------------------------------------------------------------------


HOLE_NAMES: tuple[str, ...] = ("crater", "north", "south", "east", "west")


class Hole:
    """A single bidirectional port on the anthill.

    Each hole is backed by a Unix-domain socket. It can be ``listen()``ed on
    (other shells dial in) and/or ``dial()``ed at a peer's path (this shell
    dials out). All connected peers are bidirectional: ``send(obj)`` broadcasts
    a JSON-encodable object to every peer, ``recv()`` returns the next inbound
    message, and ``do(code)`` evaluates Python in the first peer and returns
    its repr.
    """

    _MSG = "msg"
    _EVAL = "eval"
    _REPLY = "reply"
    _ERROR = "error"

    def __init__(self, name: str, path: str, locals_ns: dict[str, Any]) -> None:
        self.name = name
        self.path = path
        self._ns = locals_ns
        self._inbox: "queue.Queue[Any]" = queue.Queue()
        self._conns: list[socket.socket] = []
        self._lock = threading.Lock()
        self._next_id = itertools.count(1)
        self._pending: dict[int, "queue.Queue[dict[str, Any]]"] = {}
        self._server_sock: socket.socket | None = None
        self._closed = False

    # --- properties -------------------------------------------------------

    @property
    def peers(self) -> int:
        with self._lock:
            return len(self._conns)

    @property
    def listening(self) -> bool:
        return self._server_sock is not None

    @property
    def addr(self) -> str:
        return self.path

    # --- lifecycle --------------------------------------------------------

    def listen(self) -> "Hole":
        """Open this hole as a server so other shells can dial it."""
        if self.listening:
            return self
        try:
            os.unlink(self.path)
        except FileNotFoundError:
            pass
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.bind(self.path)
        sock.listen(8)
        self._server_sock = sock
        threading.Thread(
            target=self._accept_loop,
            name=f"hole-{self.name}-accept",
            daemon=True,
        ).start()
        return self

    def dial(self, peer_path: str) -> "Hole":
        """Connect this hole to a peer hole at ``peer_path``."""
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.connect(str(peer_path))
        self._add_conn(sock)
        return self

    def close(self) -> None:
        if self._closed:
            return
        self._closed = True
        with self._lock:
            for sock in self._conns:
                try:
                    sock.shutdown(socket.SHUT_RDWR)
                except OSError:
                    pass
                try:
                    sock.close()
                except OSError:
                    pass
            self._conns.clear()
        if self._server_sock is not None:
            try:
                self._server_sock.close()
            except OSError:
                pass
            self._server_sock = None
            try:
                os.unlink(self.path)
            except FileNotFoundError:
                pass

    # --- messaging --------------------------------------------------------

    def send(self, obj: Any) -> "Hole":
        """Broadcast a JSON-serializable object to every connected peer."""
        self._broadcast({"kind": self._MSG, "body": obj})
        return self

    def recv(self, timeout: float | None = None) -> Any:
        """Pop the next inbound message; return ``None`` on timeout."""
        try:
            return self._inbox.get(timeout=timeout)
        except queue.Empty:
            return None

    def drain(self) -> list[Any]:
        """Return all queued inbound messages without blocking."""
        items: list[Any] = []
        while True:
            try:
                items.append(self._inbox.get_nowait())
            except queue.Empty:
                break
        return items

    def do(self, code_str: str, timeout: float = 10.0) -> Any:
        """Evaluate ``code_str`` on the first connected peer and return its repr.

        Statements (``x = 1``) execute and return ``None``; expressions
        (``2 + 2``) return their ``repr``.
        """
        with self._lock:
            if not self._conns:
                raise RuntimeError(f"hole {self.name!r} has no peers")
            sock = self._conns[0]
        msg_id = next(self._next_id)
        reply_q: "queue.Queue[dict[str, Any]]" = queue.Queue()
        self._pending[msg_id] = reply_q
        self._send_to(sock, {"kind": self._EVAL, "id": msg_id, "body": code_str})
        try:
            reply = reply_q.get(timeout=timeout)
        except queue.Empty:
            self._pending.pop(msg_id, None)
            raise TimeoutError(f"no reply within {timeout}s") from None
        if reply.get("kind") == self._ERROR:
            raise RuntimeError(reply.get("body"))
        return reply.get("body")

    # --- internals --------------------------------------------------------

    def _accept_loop(self) -> None:
        sock = self._server_sock
        while sock is not None and not self._closed:
            try:
                conn, _ = sock.accept()
            except OSError:
                return
            self._add_conn(conn)

    def _add_conn(self, sock: socket.socket) -> None:
        with self._lock:
            self._conns.append(sock)
        threading.Thread(
            target=self._reader,
            args=(sock,),
            name=f"hole-{self.name}-rx",
            daemon=True,
        ).start()

    def _reader(self, sock: socket.socket) -> None:
        try:
            while True:
                hdr = self._recv_exact(sock, 4)
                if hdr is None:
                    return
                (length,) = struct.unpack("!I", hdr)
                payload = self._recv_exact(sock, length)
                if payload is None:
                    return
                try:
                    msg = json.loads(payload.decode("utf-8"))
                except (UnicodeDecodeError, json.JSONDecodeError):
                    continue
                self._handle(sock, msg)
        finally:
            with self._lock:
                if sock in self._conns:
                    self._conns.remove(sock)
            try:
                sock.close()
            except OSError:
                pass

    @staticmethod
    def _recv_exact(sock: socket.socket, n: int) -> bytes | None:
        buf = bytearray()
        while len(buf) < n:
            try:
                chunk = sock.recv(n - len(buf))
            except OSError:
                return None
            if not chunk:
                return None
            buf.extend(chunk)
        return bytes(buf)

    def _send_to(self, sock: socket.socket, msg: dict[str, Any]) -> None:
        try:
            payload = json.dumps(msg).encode("utf-8")
        except (TypeError, ValueError) as exc:
            raise TypeError(f"hole.send requires JSON-serializable data: {exc}") from None
        hdr = struct.pack("!I", len(payload))
        try:
            sock.sendall(hdr + payload)
        except OSError:
            with self._lock:
                if sock in self._conns:
                    self._conns.remove(sock)

    def _broadcast(self, msg: dict[str, Any]) -> None:
        with self._lock:
            conns = list(self._conns)
        for sock in conns:
            self._send_to(sock, msg)

    def _handle(self, sock: socket.socket, msg: dict[str, Any]) -> None:
        kind = msg.get("kind")
        if kind == self._MSG:
            self._inbox.put(msg.get("body"))
        elif kind == self._EVAL:
            self._send_to(sock, self._eval_local(msg))
        elif kind in (self._REPLY, self._ERROR):
            slot = self._pending.pop(msg.get("id"), None)
            if slot is not None:
                slot.put(msg)

    def _eval_local(self, msg: dict[str, Any]) -> dict[str, Any]:
        msg_id = msg.get("id")
        code_str = msg.get("body", "")
        try:
            try:
                obj = compile(code_str, f"<{self.name}>", "eval")
                result = eval(obj, self._ns)  # noqa: S307 — by design
                body = None if result is None else repr(result)
            except SyntaxError:
                obj = compile(code_str, f"<{self.name}>", "exec")
                exec(obj, self._ns)  # noqa: S102 — by design
                body = None
            return {"kind": self._REPLY, "id": msg_id, "body": body}
        except Exception as exc:  # noqa: BLE001
            return {
                "kind": self._ERROR,
                "id": msg_id,
                "body": f"{type(exc).__name__}: {exc}",
            }

    def __repr__(self) -> str:
        state = "listening" if self.listening else "closed"
        return f"<hole {self.name!r} {state} peers={self.peers} addr={self.path!r}>"


class Holes:
    """Collection of holes for one anthill: crater + 4 cardinal tunnels."""

    def __init__(self, locals_ns: dict[str, Any], dir_path: str | os.PathLike) -> None:
        self._dir = Path(dir_path)
        self._dir.mkdir(parents=True, exist_ok=True)
        self._holes: dict[str, Hole] = {
            name: Hole(name, str(self._dir / f"{name}.sock"), locals_ns)
            for name in HOLE_NAMES
        }

    @property
    def dir(self) -> Path:
        return self._dir

    def __getattr__(self, name: str) -> Hole:
        try:
            return self.__dict__["_holes"][name]
        except KeyError as exc:
            raise AttributeError(name) from exc

    def __getitem__(self, name: str) -> Hole:
        return self._holes[name]

    def __iter__(self):
        return iter(self._holes.values())

    def __len__(self) -> int:
        return len(self._holes)

    def listen_all(self) -> "Holes":
        for hole in self._holes.values():
            hole.listen()
        return self

    def close_all(self) -> None:
        for hole in self._holes.values():
            hole.close()
        try:
            self._dir.rmdir()
        except OSError:
            pass

    def status(self) -> str:
        rows = [f"holes ({self._dir}):"]
        for hole in self._holes.values():
            state = "listening" if hole.listening else "closed"
            rows.append(
                f"  {hole.name:<7} {state:<10} peers={hole.peers:<2} {hole.path}"
            )
        return "\n".join(rows)

    def __repr__(self) -> str:
        return self.status()


# ----------------------------------------------------------------------------
# Colony domain objects
# ----------------------------------------------------------------------------


@dataclass
class Ant:
    name: str
    role: str = "worker"
    depth: int = 0  # 0 = surface, larger = deeper in tunnels
    carrying: str | None = None

    def dig(self, n: int = 1) -> str:
        self.depth += n
        return f"{self.name} digs {n} chamber(s); now at depth {self.depth}."

    def surface(self) -> str:
        self.depth = 0
        return f"{self.name} returns to the surface."

    def pick(self, item: str) -> str:
        self.carrying = item
        return f"{self.name} picks up {item}."

    def drop(self) -> str:
        if self.carrying is None:
            return f"{self.name} has nothing to drop."
        item, self.carrying = self.carrying, None
        return f"{self.name} drops {item}."


@dataclass
class Colony:
    queen: Ant = field(default_factory=lambda: Ant("Queen", role="queen"))
    workers: list[Ant] = field(default_factory=list)

    def __post_init__(self) -> None:
        if not self.workers:
            self.workers = [Ant(f"worker_{i:02d}") for i in range(8)]

    def __len__(self) -> int:
        return 1 + len(self.workers)

    def __iter__(self):
        yield self.queen
        yield from self.workers

    def spawn(self, n: int = 1) -> list[Ant]:
        start = len(self.workers)
        new = [Ant(f"worker_{start + i:02d}") for i in range(n)]
        self.workers.extend(new)
        return new

    def map(self) -> str:
        """Sketch a cross-section of the hill with ants at their depths."""
        rows = 14
        width = 64
        base = render_anthill(width=width, rows=rows).splitlines()
        # carve a central tunnel down to max depth
        max_depth = max((a.depth for a in self), default=0) + 2
        chart = list(base)
        center = (width - 1) // 2
        for d in range(1, min(max_depth, 8) + 1):
            line_idx = rows + d  # below the ground line
            if line_idx >= len(chart):
                chart.append(" " * width)
            row = list(chart[line_idx])
            while len(row) < width:
                row.append(" ")
            row[center] = "|"
            chart[line_idx] = "".join(row)
        # place ants
        ants_at: dict[int, list[Ant]] = {}
        for a in self:
            ants_at.setdefault(a.depth, []).append(a)
        for depth, ants in ants_at.items():
            line_idx = rows + depth if depth > 0 else rows - 1
            if line_idx >= len(chart):
                continue
            row = list(chart[line_idx])
            while len(row) < width:
                row.append(" ")
            label = "Q" if any(a.role == "queen" for a in ants) else "a"
            row[center] = label
            chart[line_idx] = "".join(row)
        return "\n".join(chart)


# ----------------------------------------------------------------------------
# Shell helpers exposed in the REPL namespace
# ----------------------------------------------------------------------------


def dig(colony: Colony, depth: int = 1, n: int = 1) -> str:
    """Send ``n`` workers digging ``depth`` chambers each."""
    msgs = []
    for ant in random.sample(colony.workers, k=min(n, len(colony.workers))):
        msgs.append(ant.dig(depth))
    return "\n".join(msgs) if msgs else "no ants available"


def forage(colony: Colony, items: Iterable[str] = ("crumb", "leaf", "seed")) -> str:
    items = list(items)
    found = []
    for ant in colony.workers:
        if ant.carrying is None and random.random() < 0.5:
            found.append(ant.pick(random.choice(items)))
    return "\n".join(found) if found else "the trail is quiet"


def census(colony: Colony) -> str:
    by_depth: dict[int, int] = {}
    for a in colony:
        by_depth[a.depth] = by_depth.get(a.depth, 0) + 1
    rows = [f"colony size: {len(colony)}"]
    for d in sorted(by_depth):
        label = "surface" if d == 0 else f"depth {d}"
        rows.append(f"  {label:>10}: {by_depth[d]}")
    return "\n".join(rows)


def show(colony: Colony, holes: "Holes | None" = None) -> None:
    print(colony.map())
    if holes is not None:
        print(holes.status())


def dial(holes: "Holes", peer_addr: str, hole: str = "crater") -> Hole:
    """Dial ``peer_addr`` from ``hole`` (default crater) and return the Hole."""
    return holes[hole].dial(peer_addr)


def chat(holes: "Holes", hole: str = "crater", timeout: float | None = 0.2) -> None:
    """Drain queued messages from a hole; useful at the prompt."""
    h = holes[hole]
    while True:
        msg = h.recv(timeout=timeout)
        if msg is None:
            return
        print(f"<- {hole}: {msg!r}")


def help_anthill() -> None:
    print(
        """
Anthill shell — built-in names:

  anthill            ASCII banner string (rendered from anthill.usdc profile)
  profile            tuple of (height, max_radius) samples from the mesh
  render_anthill()   re-render the banner at any size: render_anthill(80, 18)

  colony             your Colony() — iterable of Ant objects
  queen              colony.queen
  workers            colony.workers (list[Ant])

  dig(colony, depth=1, n=1)   send n workers digging
  forage(colony)              random foraging trip
  census(colony)              population by depth
  show(colony, holes)         cross-section map + hole status

  Ant, Colony        the dataclasses behind the colony

Holes — bidirectional Unix-socket I/O ports drilled through the hill.

  holes              the 5 holes: crater, north, south, east, west
  print(holes)       address + state + peer count for every hole
  holes.crater       a Hole — listening at  holes.dir / 'crater.sock'

  holes.crater.dial(peer_addr)    connect this hole to another shell's hole
  holes.crater.send(obj)          broadcast JSON-able obj to all peers
  holes.crater.recv(timeout=None) pop next inbound message
  holes.crater.drain()            list of all queued inbound messages
  holes.crater.do('2 + 2')        eval Python on the first peer
  holes.crater.peers              live connection count

  dial(holes, addr, hole='crater')  shorthand for holes[hole].dial(addr)
  chat(holes, hole='crater')        print all queued messages on a hole

Connect two anthill shells:
  Shell A: print(holes.crater)              # copy the path it shows
  Shell B: holes.crater.dial(<that path>)   # now bidirectional
  Either:  holes.crater.send('hello')
  Other:   holes.crater.recv()              # -> 'hello'

Standard Python is available; math, random, pathlib.Path are pre-imported.
Press Ctrl-D (or call exit()) to leave the hill.
""".strip()
    )


# ----------------------------------------------------------------------------
# REPL entry point
# ----------------------------------------------------------------------------


def _build_namespace(profile: Sequence[tuple[float, float]]) -> dict[str, object]:
    colony = Colony()
    banner = render_anthill(profile=profile)
    ns: dict[str, object] = {
        "__name__": "__anthill__",
        "__doc__": "Anthill interactive shell.",
        "anthill": banner,
        "profile": tuple(profile),
        "render_anthill": render_anthill,
        "colony": colony,
        "queen": colony.queen,
        "workers": colony.workers,
        "Ant": Ant,
        "Colony": Colony,
        "Hole": Hole,
        "Holes": Holes,
        "dig": dig,
        "forage": forage,
        "census": census,
        "show": show,
        "dial": dial,
        "chat": chat,
        "help_anthill": help_anthill,
        "math": math,
        "random": random,
        "Path": Path,
    }
    return ns


def _banner_text(
    profile: Sequence[tuple[float, float]],
    holes: "Holes | None" = None,
    name: str | None = None,
) -> str:
    art = render_anthill(profile=profile)
    py_ver = sys.version.split()[0]
    label = f" '{name}'" if name else ""
    parts = [
        "",
        art,
        "",
        f"  anthill shell{label} — Python {py_ver}",
        "  shape sourced from anthill.usdc (volcano_001 mesh)",
    ]
    if holes is not None:
        parts.append(f"  holes at: {holes.dir}")
        parts.append(
            "  "
            + ", ".join(
                f"{h.name}{'*' if h.listening else ''}" for h in holes
            )
            + "   (* = listening)"
        )
    parts.append(
        "  type help_anthill() for residents, holes, and tools — exit() to leave."
    )
    parts.append("")
    return "\n".join(parts)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--banner-only",
        action="store_true",
        help="print the anthill banner and exit (no REPL)",
    )
    parser.add_argument(
        "--width", type=int, default=64, help="banner width in columns"
    )
    parser.add_argument(
        "--rows", type=int, default=14, help="banner height in rows"
    )
    parser.add_argument(
        "--live",
        action="store_true",
        help="re-sample the profile from anthill.usdc via pxr at startup",
    )
    parser.add_argument(
        "--name",
        default=None,
        help="anthill instance name (used for the socket dir); default = pid",
    )
    parser.add_argument(
        "--socket-dir",
        default=None,
        help="parent dir for hole sockets (default: $TMPDIR)",
    )
    parser.add_argument(
        "--no-listen",
        action="store_true",
        help="do not auto-listen on holes at startup (you can call holes.listen_all() later)",
    )
    parser.add_argument(
        "--dial",
        action="append",
        default=[],
        metavar="HOLE=PATH",
        help="dial a peer hole at startup, e.g. --dial crater=/tmp/anthill-alpha/crater.sock "
        "(may be given multiple times)",
    )
    args = parser.parse_args(argv)

    profile = _PROFILE
    if args.live:
        live = _try_live_profile()
        if live is not None:
            profile = live
        else:
            print("(could not read anthill.usdc; using cached profile)", file=sys.stderr)

    if args.banner_only:
        print(render_anthill(width=args.width, rows=args.rows, profile=profile))
        return 0

    ns = _build_namespace(profile)
    ns["anthill"] = render_anthill(width=args.width, rows=args.rows, profile=profile)

    instance_name = args.name or str(os.getpid())
    socket_base = (
        Path(args.socket_dir) if args.socket_dir else Path(tempfile.gettempdir())
    )
    hill_dir = socket_base / f"anthill-{instance_name}"
    holes = Holes(ns, hill_dir)
    ns["holes"] = holes
    ns["instance_name"] = instance_name
    atexit.register(holes.close_all)

    if not args.no_listen:
        try:
            holes.listen_all()
        except OSError as exc:
            print(f"(warning: could not open all holes: {exc})", file=sys.stderr)

    for spec in args.dial:
        if "=" not in spec:
            print(f"(ignored --dial {spec!r}: expected HOLE=PATH)", file=sys.stderr)
            continue
        hole_name, _, peer_path = spec.partition("=")
        try:
            holes[hole_name].dial(peer_path)
        except (KeyError, OSError) as exc:
            print(f"(could not dial {spec!r}: {exc})", file=sys.stderr)

    readline.set_completer(rlcompleter.Completer(ns).complete)
    readline.parse_and_bind("tab: complete")

    console = code.InteractiveConsole(locals=ns)
    sys.ps1 = "ant> "
    sys.ps2 = "...  "
    console.interact(
        banner=_banner_text(profile, holes=holes, name=instance_name),
        exitmsg="back to the surface.",
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
