import os

config.environment["HOME"] = os.environ["HOME"]
config.environment["NANORUST_BACKEND"] = lit_config.params["backend"]
config.environment["NANORUST_BACKEND_BY_PATH"] = "1"
config.environment["NANORUST_REMOTE"] = "off"
config.environment["NANORUST_NODE_DIR"] = os.path.join(config.test_exec_root, "node")
