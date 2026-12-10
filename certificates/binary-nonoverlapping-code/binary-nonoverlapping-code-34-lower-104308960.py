"""Prints the binary non-overlapping code S_k(n) of Chee, Kiah, Purkayastha
and Wang (arXiv:1209.0236, Section III), with n = 34 and k = 4, one word per
line: the words 0^k 1 w 1, where w has length n - k - 2 and no k consecutive
zeros."""

import sys

N, K = 34, 4
prefix = "0" * K + "1"


def middles(m, zeros):
    """The words of length m with no K consecutive zeros, after a run of zeros
    of the given length."""
    if m == 0:
        yield ""
        return
    for rest in middles(m - 1, 0):
        yield "1" + rest
    if zeros + 1 < K:
        for rest in middles(m - 1, zeros + 1):
            yield "0" + rest


out = sys.stdout
for w in middles(N - K - 2, 0):
    out.write(prefix + w + "1\n")
