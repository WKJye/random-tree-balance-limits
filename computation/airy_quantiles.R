# Reciprocal Brownian-area quantiles, from 15 and 35 Airy zeros.
airy_root <- function(j) {
  f <- function(a) {
    z <- 2*a^(3/2)/3
    besselJ(z, -1/3) + besselJ(z, 1/3)
  }
  bracket <- (1.5*pi*(j - 0.25 + c(-0.3, 0.3)))^(2/3)
  uniroot(f, bracket, tol=1e-13)$root
}
a <- vapply(1:35, airy_root, numeric(1))
survival <- function(y) {
  v <- (16/27)*a^3*y^2
  U <- function(z) {
    integrand <- function(u) exp(-u^6)*(1+u^6/z)^(1/6)
    6*z^(-1/6)/gamma(1/6) * integrate(integrand, 0, 3, rel.tol=1e-12)$value
  }
  4*sqrt(3)*y * sum(v^(2/3)*exp(-v)*vapply(v,U,numeric(1)))
}
quantile_y <- function(p) {
  uniroot(function(y) 1 - survival(y) - p, c(0.15, 1.5), tol=1e-12)$root
}
levels <- c(.025, .25, .50, .75, .975)
large <- vapply(levels, quantile_y, numeric(1))
a <- a[1:15]
small <- vapply(levels, quantile_y, numeric(1))
stopifnot(all(round(large, 6) == round(small, 6)))
print(data.frame(probability = levels, quantile = round(large, 6)), row.names = FALSE)
