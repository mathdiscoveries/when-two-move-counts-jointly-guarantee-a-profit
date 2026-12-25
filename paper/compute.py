"""Evaluate the seven lines of the outer bound with rational arithmetic."""
from fractions import Fraction
from ouropen_emit import Emitter

out = Emitter()
lines = [(3 - Fraction(j - 1, 2), Fraction(9, j)) for j in range(1, 8)]
cutoff = max(a / b for a, b in lines)
out.check('last zero', 128 + 2 * cutoff == Fraction(388, 3))
for nu, expected in [(128, 3), (129, Fraction(1, 2)), (Fraction(388, 3), 0)]:
    gap = (nu - 128) / Fraction(2)
    value = max([0] + [a - b * gap for a, b in lines])
    out.check('value at ' + str(nu), value == expected)
out.save()
