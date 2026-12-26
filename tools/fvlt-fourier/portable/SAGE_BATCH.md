# Optional SageBatch setup

The standard 44 tools run without SageBatch. This separate MCP server needs Linux and a Python interpreter that imports SageMath. Windows users can run both the server and client inside a Linux environment such as WSL.

**Only enable this server for trusted clients.** SageBatch executes arbitrary Python as the user running it. Jobs can change files and access the network. The time limit and output cap provide no security boundary.

## Check your environment

Activate your SageMath environment and change to the extracted directory. The following commands use its Python interpreter.

~~~sh
python -c 'from sage.all import ComplexBallField; import sys; print(sys.executable, ComplexBallField(200).prec())'
python -B test_sage_batch.py
~~~

The first command prints the interpreter path and 200. If the import fails, install SageMath for Linux or select an environment with SageMath installed. Some distributions do not implement the older `sage -python` shortcut. Use the interpreter printed above.

The test copies the standalone server into a temporary directory. It checks malformed input, recovery, privilege annotations and a real 200-bit calculation with a SHA-256 receipt. The test cleans up the generated job files.

## Add a separate stdio server

Substitute the actual interpreter and script paths below. Adapt the outer key to your MCP client.

~~~json
{
  "mcpServers": {
    "sage-batch": {
      "command": "/absolute/path/to/sage-environment/bin/python",
      "args": ["-B", "/absolute/path/to/sage_batch.py"]
    }
  }
}
~~~

After reconnecting, check that this server lists just `SageBatch`. Try the following arguments.

~~~json
{"code":"print(CBF(1) / 3, CBF.prec())","precision":200,"timeConstraint":60}
~~~

Use Python syntax, including `**` for powers. Each invocation runs in a new process. `CBF` and `RBF` use 53–4096 bits, default 200. Timeouts range from 1 to 120 seconds including startup. Only one job runs per private storage directory at a time.

The server saves code, stdout, stderr and receipts under `~/.fvlt-sage/batch-results`. To choose a different location, set `FVLT_SAGE_DIR` to an absolute private writable directory in the server environment. The caller receives the job directory path and output. Keep these artifacts private. A receipt records a computation and supplies no Lean proof.
