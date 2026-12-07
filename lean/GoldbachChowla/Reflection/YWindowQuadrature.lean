import GoldbachChowla.Reflection.YWindowGrid
import Mathlib.Data.Rat.Defs

/-! Exact rational quadrature arithmetic used by the grid caps. This module
checks the midpoint values together with the paper's stated error radii.
Identifying those radii as upper bounds for the real integration errors is
a separate analytic step. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GoldbachChowla.YWindow

def quadScale : ℕ := 10^26

def atMidpoint (lo hi count i : ℕ) : ℚ :=
  ((lo : ℚ) + ((2*i+1 : ℕ) : ℚ) * ((hi-lo : ℕ) : ℚ) / ((2*count : ℕ) : ℚ)) / 1000

def rationalKernel (a b c e : ℚ) : ℚ :=
  let d := 1-a-b-c-e
  let term := fun x : ℚ => (2+d-2*x)*x/(1-x)
  3*d-1 + term a + term b + term c + term e

def floorScaled (q : ℚ) : ℕ :=
  let u := q * (quadScale : ℚ)
  u.num.toNat / u.den

def ceilScaled (q : ℚ) : ℕ :=
  let u := q * (quadScale : ℚ)
  roundUp u.num.toNat u.den

def kernelVolume : ℚ := (5/1000)*(6/1000)*(5/1000)*(7/1000)

def kernelMidpointFloor : ℕ :=
  fastSum 8 fun i => fastSum 8 fun j => fastSum 8 fun k => fastSum 8 fun l =>
    let a := atMidpoint 101 106 8 i
    let b := atMidpoint 107 113 8 j
    let c := atMidpoint 116 121 8 k
    let e := atMidpoint 177 184 8 l
    floorScaled (kernelVolume / 8^4 * rationalKernel a b c e /
      ((1-a-b-c-e)*a*b*c*e))

def kernelMidpointRadius : ℕ :=
  ceilScaled (kernelVolume * (530 / ((476/1000)*(101/1000)*(107/1000)*(116/1000)*(177/1000))) *
    ((5/1000)^2 + (6/1000)^2 + (5/1000)^2) / (24*8^2) +
    kernelVolume * (530 / ((476/1000)*(101/1000)*(107/1000)*(116/1000)*(177/1000))) *
    (7/1000)^2 / (24*8^2))

theorem kernel_quadrature_arithmetic :
    157256938 * 10^13 ≤ kernelMidpointFloor - kernelMidpointRadius ∧
      kernelMidpointFloor + 8^4 + kernelMidpointRadius ≤ 157266201 * 10^13 := by
  decide +kernel

def reverseVolume : ℚ := (5/1000)*(6/1000)*(5/1000)

def reverseMidpointFloor : ℕ :=
  fastSum 12 fun i => fastSum 12 fun j => fastSum 12 fun k =>
    let a := atMidpoint 101 106 12 i
    let b := atMidpoint 107 113 12 j
    let c := atMidpoint 116 121 12 k
    floorScaled (reverseVolume / 12^3 * 2 * rationalKernel a b c (177/1000) /
      (a*b*c*(1/2-a-b-c-2/10^6)))

def reverseMidpointRadius : ℕ :=
  ceilScaled (reverseVolume * (1200 / ((159998/10^6)*(101/1000)*(107/1000)*(116/1000))) *
    ((5/1000)^2 + (6/1000)^2 + (5/1000)^2) / (24*12^2))

theorem reverse_quadrature_arithmetic :
    235709475 * 10^15 ≤ reverseMidpointFloor - reverseMidpointRadius ∧
      reverseMidpointFloor + 12^3 + reverseMidpointRadius ≤ 235713942 * 10^15 := by
  decide +kernel

end GoldbachChowla.YWindow
