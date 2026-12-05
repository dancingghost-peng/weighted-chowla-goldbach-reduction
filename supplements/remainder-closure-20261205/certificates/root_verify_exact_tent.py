"""Portable exact checks for ../paper/F6_COMPLETE_SMALL_PRIMES.md.

Finite examples and scalar inputs only: this program proves no analytic
estimate, runs no Lean build, and proves no complete remainder bound.
"""
from fractions import Fraction as F
from pathlib import Path
from random import Random
import json

ROOT=Path(__file__).resolve().parent
H,delta,rho=F(548,5),F(1,1000),F(124999,1000000)
h=F(1,2)-2*delta
log48_cap,log49_cap=F(31,8),F(39,10)
log_square_cap=log48_cap**2+log49_cap**2
assert log_square_cap==F(48361,1600)

def exp_lower(x,degree=24):
    term=F(1); out=term
    for k in range(1,degree+1):
        term*=x/k; out+=term
    return out

assert exp_lower(log48_cap)>48
assert exp_lower(log49_cap)>49
tent_area_cases=0
for a,b in [(F(1,10**9),F(1,1000)),(F(37,50000),F(38,50000)),
            (F(1,10**7),F(1,10**7)),(F(1,2000),F(1,1000))]:
    # Exact integral of u, a, a+b-u on [0,a],[a,b],[b,a+b].
    area=a*a/2+a*(b-a)+a*a/2
    assert area==a*b
    tent_area_cases+=1

price=H*log_square_cap*delta**2/(2*rho*h*h)
assert price==F(828182125,15500125998)
safe=F(535,10000)
margin=safe-price
assert margin==F(1074615893,15500125998000)>0
small_end=F(53870592000)*delta/10**13
assert price+small_end<safe
assert F(1159,10000)-F(8,1000)-safe==F(544,10000)

# These six prices and the source mass are external analytic inputs.
# Only their exact addition and strict conditional budget gap are checked.
six_prices = {
    'D3_032': F(2207934023,62500000000),
    'D4_022': F(7790937279,500000000000),
    'Q5': F(874863,83333000),
    'Q6': F(6759,8782400),
    'Q2_small': F(24383,387072),
    'Q2_edge': F(0),
}
paid_unrounded = sum(six_prices.values(),F(0))
assert paid_unrounded == F(5421415744659378883,43312326750000000000)
sigma=F(1,10**6)
affine_upper=F(7142967069684,10**12)
high_upper=F(1993559831955,10**12)+F(444458667122,10**12)
higher_rank_mass=F(250981664666,10**14)
for I,J,lam,c,cap in [
    (F(3604282734863,10**15),F(79042556422592,10**15),
     F(1039,3000),F(1),six_prices['D3_032']),
    (F(38684553,12374140625),F(7536332371,62500000000),
     F(7,25),F(1,2),six_prices['D4_022']),
]:
    numerical_price=c*(I*(affine_upper/(1-32*sigma)+high_upper)
                       +4*higher_rank_mass*J*(1-2*lam)/(1-2*lam-4*sigma))
    assert numerical_price<=cap
paper_mass = F(2525476736942864594536223472245706227658319768141223470820071,
               10472365722628063936316275515825590730134687643000000000000000)
lean_mass_input = F(23650126254228,10**14)
assert paper_mass-paid_unrounded-F(1159,10000)>0
assert lean_mass_input-paid_unrounded-F(1113,10000)>0
assert F(1254,10000)+F(1159,10000)>paper_mass

# Original strict divisor-head kernel vs the independent complementary tent
# representation, including small coordinates far below the old double window.
rng=Random(7415)
D=10**9
checked=active=excluded=0
for _ in range(1400):
    a_int=rng.randrange(1,1000000)
    b_int=rng.randrange(a_int,1000001)
    total=D-a_int-b_int
    cuts=sorted(rng.sample(range(10000000,total-10000000),3))
    big=[cuts[0],cuts[1]-cuts[0],cuts[2]-cuts[1],total-cuts[2]]
    if min(big)<10000000: continue
    small=[F(a_int,D),F(b_int,D)]
    coords=small+[F(x,D) for x in big]
    subset_sums=[sum((coords[i] for i in range(6) if mask>>i&1),F(0)) for mask in range(64)]
    if F(1,2) in subset_sums:
        excluded+=1; continue
    original=-sum(((-1)**mask.bit_count()*s for mask,s in enumerate(subset_sums) if s<F(1,2)),F(0))
    E13=E22=F(0)
    for mask in range(16):
        comp=15^mask
        if mask>=comp: continue
        t=sum((coords[i+2] for i in range(4) if mask>>i&1),F(0))
        u=F(1,2)-t
        T=max(F(0),min(small[0],u,sum(small)-u))
        kind=min(mask.bit_count(),comp.bit_count())
        if kind==1: E13+=2*T
        elif kind==2: E22+=2*T
        else: assert T==0
    assert original==E22-E13
    assert E13<=2*small[0] and E22<=6*small[0]
    assert -2*small[0]<=original<=6*small[0]
    checked+=1; active+=original!=0

report={'passed':True,'scope':'Exact constants and finite kernel geometry; paper analytic inputs are not proved by this program',
 'log48_cap':str(log48_cap),'exp_log48_cap_degree24_lower':str(exp_lower(log48_cap)),
 'log49_cap':str(log49_cap),'exp_log49_cap_degree24_lower':str(exp_lower(log49_cap)),
 'tent_area_cases':tent_area_cases,'geometry_cases':checked,'nonzero_kernel_cases':active,'half_subset_cases_excluded':excluded,
 'whole_limsup_price_upper':str(price),'whole_limsup_price_decimal':float(price),
 'safe_eventual_price':str(safe),'margin':str(margin),
 'fixed_eta_small_end_charge':str(small_end),
 'external_six_analytic_price_inputs':{k:str(v) for k,v in six_prices.items()},
 'external_unrounded_paid_price_sum':str(paid_unrounded),
 'external_paper_mass_input':str(paper_mass),
 'conditional_paper_budget_gap':str(paper_mass-paid_unrounded-F(1159,10000)),
 'rounded_0_1254_and_0_1159_are_incompatible':True,
 'conditional_remaining_target_after_F5_and_full_F6':str(F(544,10000)),
 'budget_input_note':'The remainder targets require the stated external source-mass and analytic-price inputs; none is proved by this program.',
 'complete_R_bound_proved_by_this_program':False,
 'this_program_formalizes_analysis':False,'this_program_runs_lean':False}
(ROOT/'root_exact_tent_certificate.json').write_text(json.dumps(report,ensure_ascii=False,indent=2),encoding='utf-8')
print(json.dumps(report,ensure_ascii=True,indent=2))
