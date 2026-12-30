from pathlib import Path
from shlex import quote
import platform
import sys

from lit.formats import ShTest

config.name = "nanorust-ui"
if sys.platform == "darwin":
    config.available_features.add("darwin")
machine = platform.machine().lower()
if machine in ("arm64", "aarch64"):
    config.available_features.add("aarch64")
elif machine in ("x86_64", "amd64"):
    config.available_features.add("x86_64")
config.test_format = ShTest()
config.suffixes = [".rs", ".nir"]
config.excludes = ["Inputs"]
config.test_source_root = str(Path(__file__).resolve().parent)
config.test_exec_root = lit_config.params["exec_root"]

for name, param in [
    ("%rustc", "rustc"),
    ("%nanorust-ir", "ir"),
    ("%nanorust-bench", "bench"),
    ("%nanorust", "driver"),
    ("%FileCheck", "filecheck"),
    ("%llvm-objdump", "objdump"),
]:
    config.substitutions.append((name, quote(lit_config.params[param])))

backend = quote("-Zcodegen-backend=" + lit_config.params["backend"])
config.substitutions.append(("%backend", backend))
