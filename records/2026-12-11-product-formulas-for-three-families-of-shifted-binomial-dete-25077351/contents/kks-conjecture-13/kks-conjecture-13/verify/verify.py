"""Exact fixed-shift checks for the E-determinant product identities.

For each shift x and residue a it checks, on a finite window of rows and columns, the diagonal
value D_a(x,x)/D_a(x,0) against the product and the column relations used in the proof of
Lemma 1 of the paper. It computes no determinant with n > x. That these finite checks cover
every n >= x is the content of Lemma 1 and is not checked here. Requires SymPy.
"""

import argparse
from fractions import Fraction
from math import comb, factorial

from sympy import Matrix


def integer_binomial(upper, lower):
    if upper >= 0:
        return comb(upper, lower)
    return (-1) ** lower * comb(lower - upper - 1, lower)


def entries(rows, columns, shift, residue, coefficient_form=False):
    def entry(i, j):
        k = 3 * j + residue
        if coefficient_form:
            return (-1) ** k * (
                3 ** (i + shift) * integer_binomial(shift - i - 1, k)
                + integer_binomial(i + 3 * shift - 1, k)
            )
        return (
            3 ** (i + shift) * integer_binomial(i + k - shift, k)
            + integer_binomial(-i + k - 3 * shift, k)
        )

    return Matrix(rows, columns, entry)


def multiplier(shift):
    coefficients = [1]
    for _ in range(shift):
        previous = coefficients
        coefficients = [0] * (len(previous) + 2)
        for i, value in enumerate(previous):
            for j, factor in enumerate((1, -3, 3)):
                coefficients[i + j] += value * factor
    return coefficients


def multiply_series(matrix, coefficients):
    return Matrix(matrix.rows, matrix.cols, lambda i, j: sum(
        coefficients[k] * matrix[i - k, j]
        for k in range(min(i + 1, len(coefficients)))
    ))


def difference_columns(matrix, shift):
    return Matrix(matrix.rows, matrix.cols, lambda i, j: sum(
        (-1) ** k * comb(shift, k) * matrix[i, j - k]
        for k in range(min(j, shift) + 1)
    ))


def scale(shift, residue):
    xi = Fraction(1)
    for i in range(2, shift + 1):
        xi *= Fraction(
            3 * factorial(i - 1) * factorial(4 * i - 4) * factorial(4 * i - 3),
            2 * factorial(3 * i - 3) ** 2 * factorial(3 * i - 2),
        )
    offsets = (0, 2, 1)
    distinguished_residue = (residue + 1) % 3
    numerator = 2 if shift % 3 == distinguished_residue else 1
    denominator = 2 if distinguished_residue == 0 else 1
    return xi * (-1) ** ((shift + offsets[residue]) // 3) * Fraction(numerator, denominator)


def check(shift, residue):
    # Later tail columns have order >= shift in both summands.
    required_tail_columns = max(0, (shift + 1 - residue) // 3)
    columns = shift + required_tail_columns
    max_pole_order = 3 * shift + residue - 2
    # For the independent rational-function check, the numerator over the
    # common denominator of degree 2*max_pole_order has degree below rows.
    rows = 2 * max_pole_order + 2 * shift
    base = difference_columns(entries(rows, columns, 0, residue), shift)
    shifted = multiply_series(
        entries(rows, columns, shift, residue), multiplier(shift)
    )

    base_block = base[:shift, :shift]
    shifted_block = shifted[:shift, :shift]
    base_det = base_block.det(method="bareiss")
    shifted_det = shifted_block.det(method="bareiss")
    assert base_det != 0
    assert shifted_det == scale(shift, residue) * base_det

    tail = base[:shift, shift:]
    assert tail == shifted[:shift, shift:]
    old_coordinates = base_block.inv(method="DM") * tail
    assert (shifted[:2 * shift, :shift] - base[:2 * shift, :shift]) * old_coordinates == Matrix.zeros(2 * shift, required_tail_columns)

    # Independent check using a different binomial representation, distinct
    # solves for the two column spans, and the full rational degree bound.
    other_base = difference_columns(
        entries(rows, columns, 0, residue, coefficient_form=True), shift
    )
    other_shifted = multiply_series(
        entries(rows, columns, shift, residue, coefficient_form=True),
        multiplier(shift),
    )
    other_tail = other_shifted[:shift, shift:]
    lhs = other_base[:, :shift] * (other_base[:shift, :shift].inv(method="GE") * other_tail)
    rhs = other_shifted[:, :shift] * (other_shifted[:shift, :shift].inv(method="GE") * other_tail)
    assert lhs == rhs
    assert other_base[:shift, :shift].det(method="domain-ge") == base_det
    assert other_shifted[:shift, :shift].det(method="domain-ge") == shifted_det


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-shift", type=int, default=24)
    arguments = parser.parse_args()
    for x in range(1, arguments.max_shift + 1):
        for alpha in range(3):
            check(x, alpha)
        print(f"x={x}: finite-window checks pass for all three residues", flush=True)
