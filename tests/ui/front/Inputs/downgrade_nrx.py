import pathlib
import sys

for path in pathlib.Path(sys.argv[1]).glob("*.nrx"):
    with path.open("r+b") as file:
        file.seek(8)
        file.write((1).to_bytes(4, "little"))
