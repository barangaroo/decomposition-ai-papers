"""Shared guard for the verification scripts in this folder.

Every check is an assert statement, so the scripts refuse to run when Python
optimization (python -O) has removed assertions.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
