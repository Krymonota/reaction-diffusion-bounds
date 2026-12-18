"""Verify the finite calculations in the paper with integer and rational arithmetic."""

from fractions import Fraction

from polynomial import check, variables


def energy():
    a, e, h = variables("a E1 Ea")
    check(
        "Mixed energy after squaring",
        a * (e + h) * (e + h) - (1 + a) * (1 + a) * e * h,
        (a * e - h) * (e - a * h),
    )
    print("Mixed energy factorization verified.")


def orientation():
    # u and v here are the spatial derivatives of the two heat potentials.
    u, v, w, z = variables("U1_x Ua_x w1 wa")
    fc, fv, x, q = variables("f_c f_v x q")
    jacobian = u * z - v * w
    qt = z * fv - w * fc
    qx = v * fv - u * fc
    d1, da = w + x * u, z + x * v
    check("N_a", qt * v - qx * z, jacobian * fc)
    check("N_1", qt * u - qx * w, jacobian * fv)
    check("Change of time coordinate", u * da - v * d1, jacobian)
    check("Exterior determinant", d1 * z - da * w, x * jacobian)

    for name, dx, dt, physical in [("1", u, w, d1), ("a", v, z, da)]:
        check(
            f"Time change for N_{name}",
            (qt + x * qx) * dx - qx * physical,
            qt * dx - qx * dt,
        )
        # In the stationary tail q_tau = q and x q_x = -q.
        check(f"Tail x N_{name}", x * q * dx + q * dt, q * physical)

    # Clear the denominator 32 in the bound for x^2 J^+ / g_a.
    (b,) = variables("B0")
    check("Exterior lower bound", 6 * (3 + 4 * b) - (5 + 4 * b), 13 + 20 * b)
    print("Both orientations, the time change and the exterior bound verified.")


def collar():
    bp, p, dp, h, z, qc, qs = variables("b' P P' eta' z Q_c Q_s")
    for j in [-1, 1]:
        # eta times the s derivative of z at fixed c.
        dz = -j * bp - z * h
        derivative = qs + qc * (bp + j * h * p + j * dp * dz)
        mixture = dp * qs + (1 - dp) * (qs + bp * qc)
        check(f"Edge {j}", derivative, mixture + j * h * (p - z * dp) * qc)
    print("The chain rule at both edges of the inverse strip verified.")


def integral_diverges(n, a, p, nu):
    """For B(v) comparable to v^gamma / ((log v)^p (log log v)^nu)."""
    if n < 1 or a <= 1:
        raise ValueError("The test assumes n >= 1 and a > 1.")
    log_power = (p - Fraction(n, 2)) * (a - 1)
    if log_power == -1:
        return nu * (a - 1) >= -1
    return log_power > -1


def logarithms():
    a, m, p, nu = variables("a m p nu")
    # Coefficients of log L and log log L in R, where L = log tau.
    r1 = a * m - (a - 1) * p
    r2 = (-1) * (a - 1) * nu
    check("Slow log power", m - r1, (a - 1) * (p - m))
    check("Slow iterated log power", 0 - r2, (a - 1) * nu)
    check("Fast log power times a", a * m - r1, (a - 1) * p)

    assert [integral_diverges(n, 2, 0, 0) for n in (1, 2, 3)] == [True, True, False]
    for n in (1, 2, 3, 5, 10):
        for a in (Fraction(3, 2), Fraction(2), Fraction(7, 3)):
            critical_nu = -1 / (a - 1)
            critical_p = Fraction(n, 2) + critical_nu
            assert integral_diverges(n, a, critical_p, critical_nu)
            assert not integral_diverges(n, a, critical_p, critical_nu - 1)
            assert integral_diverges(n, a, critical_p + 1, critical_nu - 1)
            assert not integral_diverges(n, a, critical_p - 1, critical_nu + 1)
    print("Logarithmic powers, the dimension table and threshold cases verified.")


def comparisons():
    # With y = exp(-t), the constant solution is (y, 2-y).
    (y,) = variables("y")
    check("Conserved sum", y + (2 - y), 2)
    check("Excess over 1", (2 - y) - 1, 1 - y)
    # exp(t) <= 1/(1-t) on [0,1), by its power series.
    for k in (1, 2, 3):
        t = Fraction(k, 10)
        assert 0 < t / (1 - t) < 1
    print("Constant solution and three interior test points verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE. The checks use assertions.")
    energy()
    orientation()
    collar()
    logarithms()
    comparisons()
