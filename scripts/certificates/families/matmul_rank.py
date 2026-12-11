"""Ranks of small matrix multiplication tensors."""

import re
from collections import defaultdict
from fractions import Fraction
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..witness import read_witness_data

# Coefficients are integers or fractions a/b, such as -1, 1/2 or -3/4
COEFFICIENT = re.compile(r"[+-]?\d+(/\d+)?")


def matmul_rank_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.MatMulRank.{name}", [params["n"], params["m"], params["p"], value]


def read_matrix(text: str, rows: int, cols: int, where: str) -> dict[tuple[int, int], Fraction]:
    """A rows x cols matrix of rational coefficients, given row by row and
    separated by whitespace, as its nonzero entries by (row, column)."""
    entries = text.split()
    if len(entries) != rows * cols:
        raise CertificateError(f"{where} has {len(entries)} coefficients, not {rows} x {cols} = {rows * cols}")
    matrix = {}
    for index, entry in enumerate(entries):
        if not COEFFICIENT.fullmatch(entry):
            raise CertificateError(f"{where}: {entry!r} isn't an integer or fraction")
        x = Fraction(entry)
        if x != 0:
            matrix[divmod(index, cols)] = x
    return matrix


def matmul_rank_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """R(<n,m,p>) <= value is witnessed by at most value terms u (x) v (x) w,
    with u an n x m, v an m x p and w a p x n matrix of rational coefficients,
    that sum to the tensor <n,m,p> = sum_{i,j,k} a_ij (x) b_jk (x) c_ki: the
    coefficient of a_ij (x) b_j'k (x) c_k'i' in the sum is 1 if j = j', k = k'
    and i' = i, and 0 otherwise. The sum is computed exactly.

    Each line of the witness is one term: the coefficients of u, v and w, each
    row by row, separated by semicolons. So the product A B is computed with
    one multiplication per line, (sum u_ij A_ij)(sum v_jk B_jk), and entry
    (i, k) of A B is the sum of these products times w_ki.
    """
    if cert["witness"].get("format") != "matmul":
        raise CertificateError("Matrix multiplication witnesses must use format: matmul")
    n, m, p = params["n"], params["m"], params["p"]
    lines = [line for line in read_witness_data(cert).splitlines() if line.strip()]
    if len(lines) > value:
        raise CertificateError(f"Witness has {len(lines)} terms, more than {value}")
    total: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for t, line in enumerate(lines, start=1):
        parts = line.split(";")
        if len(parts) != 3:
            raise CertificateError(f"Term {t} must have three matrices separated by semicolons")
        u = read_matrix(parts[0], n, m, f"Term {t}, first matrix")
        v = read_matrix(parts[1], m, p, f"Term {t}, second matrix")
        w = read_matrix(parts[2], p, n, f"Term {t}, third matrix")
        for (i, j), x in u.items():
            for (j2, k), y in v.items():
                xy = x * y
                for (k2, i2), z in w.items():
                    total[i, j, j2, k, k2, i2] += xy * z
    for i in range(n):
        for j in range(m):
            for k in range(p):
                if total.pop((i, j, j, k, k, i), 0) != 1:
                    raise CertificateError(
                        f"The coefficient of a_{i + 1}{j + 1} b_{j + 1}{k + 1} c_{k + 1}{i + 1} isn't 1")
    for (i, j, j2, k, k2, i2), x in total.items():
        if x != 0:
            raise CertificateError(
                f"The coefficient of a_{i + 1}{j + 1} b_{j2 + 1}{k + 1} c_{k2 + 1}{i2 + 1} is {x}, not 0")


FAMILIES = {
    "matmul-rank": Family(
        id_pattern=re.compile(r"matmul-rank-(?P<n>\d+)-(?P<m>\d+)-(?P<p>\d+)"),
        lean_module="LeapsInBounds.Statements.MatMulRank",
        lean_statement=matmul_rank_lean_statement,
        check_witness=matmul_rank_check_witness,
        witness_bound="upper",
    ),
}
