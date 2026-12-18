import LogTest

/-!
# Integral tests used in Section 1

The first two results concern a measurable, eventually positive function B
with two-sided bounds at infinity. The last one takes B(v) = log(1 + exp(v²))
and dimension n > 0. None of the three results assumes a solution of a
differential equation.
-/

#print axioms LogTest.test_criterion
#print axioms LogTest.first_cutoff
#print axioms LogTest.exponential_cap
