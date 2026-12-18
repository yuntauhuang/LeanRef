"""Build the manual and a flat CTAN distribution. No network operations."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "tex"
FILES = ("README.md", "LICENSE", "leanref.sty", "leanref.tex", "leanref.pdf")


def build(directory: Path) -> None:
    for name in FILES:
        if name == "leanref.pdf":
            continue
        source = (ROOT if name == "LICENSE" else TEX) / name
        text = source.read_text(encoding="utf-8-sig")
        (directory / name).write_bytes(text.encode("utf-8"))

    args = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-file-line-error",
            "-interaction=nonstopmode", "leanref.tex"]
    for _ in range(2):
        result = subprocess.run(args, cwd=directory, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout.decode("utf-8", errors="replace"))
    log = (directory / "leanref.log").read_text(encoding="utf-8", errors="replace")
    issues = [line for line in log.splitlines() if re.search(
        r"Overfull \\[hv]box|Missing character:|LaTeX Warning:", line)]
    if issues:
        raise SystemExit("\n".join(issues))


def main() -> None:
    dist = ROOT / "dist"
    dist.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory() as work:
        stage = Path(work)
        build(stage)
        archive = dist / "leanref.zip"
        with ZipFile(archive, "w") as output:
            for name in FILES:
                info = ZipInfo.from_file(stage / name, "leanref/" + name)
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                info.internal_attr = int(not name.endswith(".pdf"))
                output.writestr(info, (stage / name).read_bytes(), compress_type=ZIP_DEFLATED)
        with ZipFile(archive) as package:
            if package.testzip() or package.namelist() != ["leanref/" + f for f in FILES]:
                raise SystemExit("Invalid CTAN archive")
        shutil.copyfile(stage / "leanref.pdf", TEX / "leanref.pdf")
        print(f"Built {archive} ({archive.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
