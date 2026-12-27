import Bound.Exported.RenewalResolution
import Bound.AtlasEdges

namespace Patrolling.RenewalCoefficient

def SlowVisitor (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < 5*a ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b c)+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic b d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic c d)+(atlasHarmonic a d)+(atlasHarmonic b d)

def ThreeEqual (a b c d : ℝ) : Prop :=
  2*((81/152)*(a+b+c+d)) < 3*c+d

def SlowGain (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (a+b+c+d)/2+6*a

def SlowPositive (a b c d : ℝ) : Prop :=
  0 < a

def FastReturn (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic b d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic c d)+(atlasHarmonic a d)+(atlasHarmonic b d) ∨ a+d < 2*c

def SlowCut (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < c/2+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a c)+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b c)+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ 2*((81/152)*(a+b+c+d)) < 2*b+c+d

def Leader (a b c d : ℝ) : Prop :=
  2*((81/152)*(a+b+c+d))-(a+b+c+d) < d-c

def Third (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < 4*b ∨ (81/152)*(a+b+c+d) < 2*b+d/2 ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a c)+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b c)+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic b d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic c d)+(atlasHarmonic a d)+(atlasHarmonic b d)

def Omit (a b c d : ℝ) : Prop :=
  2*((81/152)*(a+b+c+d)) < 5*b+6*a ∨ 2*((81/152)*(a+b+c+d)) < 3*b+d+6*a ∨ 2*((81/152)*(a+b+c+d)) < b+c+d+6*a ∨ 2*((81/152)*(a+b+c+d)) < 2*d+6*a

def Coupled (a b c d : ℝ) : Prop :=
  2*((81/152)*(a+b+c+d)) < b+2*c+d ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d)

def MidOmit (a b c d : ℝ) : Prop :=
  2*((81/152)*(a+b+c+d)) < 5*b+6*a ∨ 14*((81/152)*(a+b+c+d)) < 20*c+42*a ∨ 18*((81/152)*(a+b+c+d)) < 20*d+54*a

def WideOmit (a b c d : ℝ) : Prop :=
  16*((81/152)*(a+b+c+d)) < 41*b+48*a ∨ 28*((81/152)*(a+b+c+d)) < 41*c+84*a ∨ 38*((81/152)*(a+b+c+d)) < 41*d+114*a

def MiddleCut (a b c d : ℝ) : Prop :=
  2*((81/152)*(a+b+c+d)) < a+2*c+d ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic b d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic c d)+(atlasHarmonic a d)+(atlasHarmonic b d)

def Midpoint (a b c d : ℝ) : Prop :=
  6*((81/152)*(a+b+c+d)) < 6*d+7*a ∨ 4*((81/152)*(a+b+c+d)) < 4*d+b+c ∨ 20*((81/152)*(a+b+c+d)) < 27*d

def HarmonicTeam (a b c d : ℝ) : Prop :=
  2*((81/152)*(a+b+c+d)) < 2*b+c+d ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b c+c ∨ 2*((81/152)*(a+b+c+d)) < 3*c ∨ (81/152)*(a+b+c+d) < 3*atlasHarmonic b c+d/2 ∨ (81/152)*(a+b+c+d) < c/2+atlasHarmonic b c+d/2 ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d)

def CrossGuard (a b c d : ℝ) : Prop :=
  d/2 ≤ 2*(9/8:ℝ)*a ∨ (81/152)*(a+b+c+d) < (1-0)*d ∨ (81/152)*(a+b+c+d) < (c+b+d)/2+(9/8:ℝ)*a ∨ (81/152)*(a+b+c+d) < (d+c+b)/2 ∨ (81/152)*(a+b+c+d) < (d+c)/2+(3+2*0-2*(9/8:ℝ))*b

def CrossChain25 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (2-1)*d ∨ (81/152)*(a+b+c+d) < (1+(1/6:ℝ))*d ∨ (81/152)*(a+b+c+d) < (1/2+(7/6:ℝ))*a+c/2 ∨ (81/152)*(a+b+c+d) < (1/2+(1/6:ℝ))*d+c/2 ∨ (81/152)*(a+b+c+d) < (1/2+1)*a+(1/2+(1/3:ℝ))*b+c/2 ∨ (81/152)*(a+b+c+d) < (3/2-1)*d+(1/2+(1/3:ℝ))*b+c/2

def CrossChain27 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (2-1)*d ∨ (81/152)*(a+b+c+d) < (1+(1/8:ℝ))*d ∨ (81/152)*(a+b+c+d) < (1/2+(9/8:ℝ))*a+c/2 ∨ (81/152)*(a+b+c+d) < (1/2+(1/8:ℝ))*d+c/2 ∨ (81/152)*(a+b+c+d) < (1/2+1)*a+(1/2+(3/8:ℝ))*b+c/2 ∨ (81/152)*(a+b+c+d) < (3/2-1)*d+(1/2+(3/8:ℝ))*b+c/2

def Formula12 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(d/2) ∨ (81/152)*(a+b+c+d) < d/2+(c/2+(3-(14/25:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < d/2+((14/25:ℝ)*d/2+(3-(14/25:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(c/2+(3-(14/25:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+((14/25:ℝ)*d/2+(3-(14/25:ℝ))*atlasHarmonic b d/2)

def CrossRadius1 (a b c d : ℝ) : Prop :=
  d/2 ≤ 2*(35/32:ℝ)*a ∨ (81/152)*(a+b+c+d) < (1-0)*d ∨ (81/152)*(a+b+c+d) < (c+b+d)/2+(35/32:ℝ)*a ∨ (81/152)*(a+b+c+d) < (d+c+b)/2 ∨ (81/152)*(a+b+c+d) < (d+c)/2+(3+2*0-2*(35/32:ℝ))*b

def CrossRadius2 (a b c d : ℝ) : Prop :=
  d/2 ≤ 2*(39/32:ℝ)*a ∨ (81/152)*(a+b+c+d) < (1-0)*d ∨ (81/152)*(a+b+c+d) < (c+b+d)/2+(39/32:ℝ)*a ∨ (81/152)*(a+b+c+d) < (d+c+b)/2 ∨ (81/152)*(a+b+c+d) < (d+c)/2+(3+2*0-2*(39/32:ℝ))*b

def TwoWindows0 (a b c d : ℝ) : Prop :=
  (1/2:ℝ)*d ≤ 2*1*a ∨ (81/152)*(a+b+c+d) < (c+b+d)/2+1*a ∨ (81/152)*(a+b+c+d) < (1/2+(39/64:ℝ))*d ∨ (81/152)*(a+b+c+d) < (39/64:ℝ)*d+c/2 ∨ (81/152)*(a+b+c+d) < (1/2:ℝ)*d+c/2+(57/64:ℝ)*b

def TwoWindows4 (a b c d : ℝ) : Prop :=
  (11/24:ℝ)*d ≤ 2*(25/24:ℝ)*a ∨ (81/152)*(a+b+c+d) < (c+b+d)/2+(25/24:ℝ)*a ∨ (81/152)*(a+b+c+d) < (1/2+(7/12:ℝ))*d ∨ (81/152)*(a+b+c+d) < (7/12:ℝ)*d+c/2 ∨ (81/152)*(a+b+c+d) < (11/24:ℝ)*d+c/2+(7/8:ℝ)*b

def CrossStrip (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*a+atlasHarmonic c d ∨ (81/152)*(a+b+c+d) < 3*c/2+atlasHarmonic a d ∨ 2*((81/152)*(a+b+c+d)) < 5*c/2+(a+d)/2+atlasHarmonic a d

def Cross14 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < 7*a ∨ 2*((81/152)*(a+b+c+d)) < 7*b ∨ 4*((81/152)*(a+b+c+d)) < 7*c ∨ (81/152)*(a+b+c+d) < d

def Cross16 (a b c d : ℝ) : Prop :=
  1*((81/152)*(a+b+c+d)) < 8*a ∨ 3*((81/152)*(a+b+c+d)) < 8*b ∨ 5*((81/152)*(a+b+c+d)) < 8*c ∨ 7*((81/152)*(a+b+c+d)) < 8*d

def CrossOff (a b c d : ℝ) : Prop :=
  60*((81/152)*(a+b+c+d)) < 533*a ∨ 150*((81/152)*(a+b+c+d)) < 533*b ∨ 310*((81/152)*(a+b+c+d)) < 533*c ∨ 500*((81/152)*(a+b+c+d)) < 533*d

def Cross13 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (13/2:ℝ)*a ∨ (81/152)*(a+b+c+d) < (13/4:ℝ)*b ∨ (81/152)*(a+b+c+d) < (13/8:ℝ)*c ∨ (81/152)*(a+b+c+d) < (13/12:ℝ)*d

def Cross61 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (534/61:ℝ)*a ∨ (81/152)*(a+b+c+d) < (178/53:ℝ)*b ∨ (81/152)*(a+b+c+d) < (178/105:ℝ)*c ∨ (81/152)*(a+b+c+d) < (267/251:ℝ)*d

def Cross10 (a b c d : ℝ) : Prop :=
  d/2 ≤ 2*(10/9:ℝ)*a ∨ (81/152)*(a+b+c+d) < (1-0)*d ∨ (81/152)*(a+b+c+d) < (c+b+d)/2+(10/9:ℝ)*a ∨ (81/152)*(a+b+c+d) < (d+c+b)/2 ∨ (81/152)*(a+b+c+d) < (d+c)/2+(3+2*0-2*(10/9:ℝ))*b

def Cross25 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (25/4:ℝ)*a ∨ (81/152)*(a+b+c+d) < (25/8:ℝ)*b ∨ (81/152)*(a+b+c+d) < (25/14:ℝ)*c ∨ (81/152)*(a+b+c+d) < (25/24:ℝ)*d

def Cross27 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (27/4:ℝ)*a ∨ (81/152)*(a+b+c+d) < (27/8:ℝ)*b ∨ (81/152)*(a+b+c+d) < (27/16:ℝ)*c ∨ (81/152)*(a+b+c+d) < (27/26:ℝ)*d

def Cross28 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < 7*a ∨ (81/152)*(a+b+c+d) < (7/2:ℝ)*b ∨ (81/152)*(a+b+c+d) < (14/9:ℝ)*c ∨ (81/152)*(a+b+c+d) < (14/13:ℝ)*d

def Cross34 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (17/2:ℝ)*a ∨ (81/152)*(a+b+c+d) < (17/6:ℝ)*b ∨ (81/152)*(a+b+c+d) < (17/10:ℝ)*c ∨ (81/152)*(a+b+c+d) < (17/16:ℝ)*d

def Cross65 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(d/2) ∨ (81/152)*(a+b+c+d) < d/2+(c/2+(3-(13/20:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < d/2+((13/20:ℝ)*d/2+(3-(13/20:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(c/2+(3-(13/20:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+((13/20:ℝ)*d/2+(3-(13/20:ℝ))*atlasHarmonic b d/2)

def Cross72 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(d/2) ∨ (81/152)*(a+b+c+d) < d/2+(c/2+(3-(18/25:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < d/2+((18/25:ℝ)*d/2+(3-(18/25:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(c/2+(3-(18/25:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+((18/25:ℝ)*d/2+(3-(18/25:ℝ))*atlasHarmonic b d/2)

def Cross59 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(d/2) ∨ (81/152)*(a+b+c+d) < d/2+(c/2+(3-(59/100:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < d/2+((59/100:ℝ)*d/2+(3-(59/100:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(c/2+(3-(59/100:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+((59/100:ℝ)*d/2+(3-(59/100:ℝ))*atlasHarmonic b d/2)

def Cross62 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(d/2) ∨ (81/152)*(a+b+c+d) < d/2+(c/2+(3-(31/50:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < d/2+((31/50:ℝ)*d/2+(3-(31/50:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+(c/2+(3-(31/50:ℝ))*atlasHarmonic b d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic a d+((31/50:ℝ)*d/2+(3-(31/50:ℝ))*atlasHarmonic b d/2)

def Pack2334 (a b c d : ℝ) : Prop :=
  (81/76)*(a+b+c+d) < 6*a + 0*b + 0*c + 0*d ∨ (81/76)*(a+b+c+d) < 0*a + 0*b + 4*c + 0*d ∨ (81/76)*(a+b+c+d) < 0*a + 0*b + 0*c + 3*d

def Formula2 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(d/2) ∨ (81/152)*(a+b+c+d) < d/2+(c/2+(3-(11/16:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < d/2+((11/16:ℝ)*d/2+(3-(11/16:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+(d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+(c/2+(3-(11/16:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+((11/16:ℝ)*d/2+(3-(11/16:ℝ))*atlasHarmonic a d/2)

def Formula3 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(d/2) ∨ (81/152)*(a+b+c+d) < d/2+(c/2+(3-(11/18:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < d/2+((11/18:ℝ)*d/2+(3-(11/18:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+(d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+(c/2+(3-(11/18:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+((11/18:ℝ)*d/2+(3-(11/18:ℝ))*atlasHarmonic a d/2)

def Formula8 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(d/2) ∨ (81/152)*(a+b+c+d) < d/2+(c/2+(3-(5/7:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < d/2+((5/7:ℝ)*d/2+(3-(5/7:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+(d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+(c/2+(3-(5/7:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+((5/7:ℝ)*d/2+(3-(5/7:ℝ))*atlasHarmonic a d/2)

def Formula10 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(d/2) ∨ (81/152)*(a+b+c+d) < d/2+(c/2+(3-(7/9:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < d/2+((7/9:ℝ)*d/2+(3-(7/9:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+(d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+(c/2+(3-(7/9:ℝ))*atlasHarmonic a d/2) ∨ (81/152)*(a+b+c+d) < 2*atlasHarmonic b d+((7/9:ℝ)*d/2+(3-(7/9:ℝ))*atlasHarmonic a d/2)

def MediumMetric25 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (25/8:ℝ)*a ∨ (81/152)*(a+b+c+d) < (25/12:ℝ)*c ∨ (81/152)*(a+b+c+d) < (25/18:ℝ)*d

def MediumStrip (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 3*b/2+atlasHarmonic c d ∨ 2*((81/152)*(a+b+c+d)) < 5*b/2+(c+d)/2+atlasHarmonic c d ∨ (81/152)*(a+b+c+d) < 3*c/2+atlasHarmonic b d ∨ 2*((81/152)*(a+b+c+d)) < 5*c/2+(b+d)/2+atlasHarmonic b d

def Medium8 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < 4*a ∨ (81/152)*(a+b+c+d) < 2*c ∨ 3*((81/152)*(a+b+c+d)) < 4*d

def Medium15 (a b c d : ℝ) : Prop :=
  4*((81/152)*(a+b+c+d)) < 15*a ∨ 8*((81/152)*(a+b+c+d)) < 15*c ∨ 2*((81/152)*(a+b+c+d)) < 3*d

def Offset137 (a b c d : ℝ) : Prop :=
  137*((81/152)*(a+b+c+d)) < 535*a ∨ 255*((81/152)*(a+b+c+d)) < 535*b ∨ 261*((81/152)*(a+b+c+d)) < 535*c ∨ 361*((81/152)*(a+b+c+d)) < 535*d

def Offset140 (a b c d : ℝ) : Prop :=
  28*((81/152)*(a+b+c+d)) < 107*a ∨ 50*((81/152)*(a+b+c+d)) < 107*b ∨ 52*((81/152)*(a+b+c+d)) < 107*c ∨ 72*((81/152)*(a+b+c+d)) < 107*d

def Medium23 (a b c d : ℝ) : Prop :=
  6*((81/152)*(a+b+c+d)) < 23*a ∨ 12*((81/152)*(a+b+c+d)) < 23*c ∨ 16*((81/152)*(a+b+c+d)) < 23*d

def Medium28 (a b c d : ℝ) : Prop :=
  2*((81/152)*(a+b+c+d)) < 7*a ∨ (81/152)*(a+b+c+d) < 2*c ∨ 5*((81/152)*(a+b+c+d)) < 7*d

def Middle22 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (11/3:ℝ)*a ∨ (81/152)*(a+b+c+d) < (11/5:ℝ)*b ∨ (81/152)*(a+b+c+d) < (11/6:ℝ)*c ∨ (81/152)*(a+b+c+d) < (11/8:ℝ)*d

def Medium17 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (17/4:ℝ)*a ∨ (81/152)*(a+b+c+d) < (17/8:ℝ)*b ∨ (81/152)*(a+b+c+d) < (17/8:ℝ)*c ∨ (81/152)*(a+b+c+d) < (17/14:ℝ)*d

def Medium27 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (27/8:ℝ)*a ∨ (81/152)*(a+b+c+d) < (9/4:ℝ)*b ∨ (81/152)*(a+b+c+d) < (27/14:ℝ)*c ∨ (81/152)*(a+b+c+d) < (27/20:ℝ)*d

def Medium29 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (29/4:ℝ)*a ∨ (81/152)*(a+b+c+d) < (29/14:ℝ)*b ∨ (81/152)*(a+b+c+d) < (29/14:ℝ)*c ∨ (81/152)*(a+b+c+d) < (29/24:ℝ)*d

def Medium32 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < 8*a ∨ (81/152)*(a+b+c+d) < 2*b ∨ (81/152)*(a+b+c+d) < 2*c ∨ (81/152)*(a+b+c+d) < (16/13:ℝ)*d

def Medium760 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (267/38:ℝ)*a ∨ (81/152)*(a+b+c+d) < (89/41:ℝ)*b ∨ (81/152)*(a+b+c+d) < (89/41:ℝ)*c ∨ (81/152)*(a+b+c+d) < (534/443:ℝ)*d

def Medium990 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (178/33:ℝ)*a ∨ (81/152)*(a+b+c+d) < (534/233:ℝ)*b ∨ (81/152)*(a+b+c+d) < (534/233:ℝ)*c ∨ (81/152)*(a+b+c+d) < (178/147:ℝ)*d

def ContactPair (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < b/2+(atlasHarmonic c d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a b)+(atlasHarmonic c d)+(atlasHarmonic d d)

def ContactTrap (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < 3*atlasHarmonic b c+d/2 ∨ (81/152)*(a+b+c+d) < 3*atlasHarmonic b d+atlasHarmonic c d ∨ (81/152)*(a+b+c+d) < (b+d)/2+atlasHarmonic c d

def ContactBridge (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < 3*atlasHarmonic b c+d/2 ∨ (81/152)*(a+b+c+d) < (b+d)/2+atlasHarmonic c d ∨ (81/152)*(a+b+c+d) < b/2+2*atlasHarmonic b d+atlasHarmonic c d ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d)

def Renewed (a b c d : ℝ) : Prop :=
  b < (4/3:ℝ)*a ∨ (81/152)*(a+b+c+d) < (b+c+d)/2 ∨ (81/152)*(a+b+c+d) < b/2+2*atlasHarmonic b c+d/2 ∨ (81/152)*(a+b+c+d) < (17/6:ℝ)*atlasHarmonic b c+d/2 ∨ (81/152)*(a+b+c+d) < (b+d)/2+atlasHarmonic c d ∨ (81/152)*(a+b+c+d) < b/2+2*atlasHarmonic b d+atlasHarmonic c d ∨ (81/152)*(a+b+c+d) < (17/6:ℝ)*atlasHarmonic b d+atlasHarmonic c d

def EarlyRenewal (a b c d : ℝ) : Prop :=
  b < (7/5:ℝ)*a ∨ (81/152)*(a+b+c+d) < (b+c+d)/2 ∨ (81/152)*(a+b+c+d) < b/2+2*atlasHarmonic b c+d/2 ∨ (81/152)*(a+b+c+d) < (14/5:ℝ)*atlasHarmonic b c+d/2 ∨ (81/152)*(a+b+c+d) < (b+d)/2+atlasHarmonic c d ∨ (81/152)*(a+b+c+d) < b/2+2*atlasHarmonic b d+atlasHarmonic c d ∨ (81/152)*(a+b+c+d) < (14/5:ℝ)*atlasHarmonic b d+atlasHarmonic c d

def PeakPair (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d)

def Peak29 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (29/4:ℝ)*a ∨ (81/152)*(a+b+c+d) < (29/14:ℝ)*b ∨ (81/152)*(a+b+c+d) < (29/14:ℝ)*c ∨ (81/152)*(a+b+c+d) < (29/24:ℝ)*d

def Peak760 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < (267/38:ℝ)*a ∨ (81/152)*(a+b+c+d) < (89/41:ℝ)*b ∨ (81/152)*(a+b+c+d) < (89/41:ℝ)*c ∨ (81/152)*(a+b+c+d) < (534/443:ℝ)*d

def Peak32 (a b c d : ℝ) : Prop :=
  (81/152)*(a+b+c+d) < 8*a ∨ (81/152)*(a+b+c+d) < 2*b ∨ (81/152)*(a+b+c+d) < 2*c ∨ (81/152)*(a+b+c+d) < (16/13:ℝ)*d

def CrossTests (a b c d : ℝ) : Prop :=
  CrossGuard a b c d ∧ CrossChain25 a b c d ∧ CrossChain27 a b c d ∧ Formula12 a b c d ∧ CrossRadius1 a b c d ∧ CrossRadius2 a b c d ∧ TwoWindows0 a b c d ∧ TwoWindows4 a b c d ∧ CrossStrip a b c d ∧ Cross14 a b c d ∧ Cross16 a b c d ∧ CrossOff a b c d ∧ Cross13 a b c d ∧ Cross61 a b c d ∧ Cross10 a b c d ∧ Cross25 a b c d ∧ Cross27 a b c d ∧ Cross28 a b c d ∧ Cross34 a b c d ∧ Cross65 a b c d ∧ Cross72 a b c d ∧ Cross59 a b c d ∧ Cross62 a b c d

def MediumTests (a b c d : ℝ) : Prop :=
  Pack2334 a b c d ∧ Formula2 a b c d ∧ Formula3 a b c d ∧ Formula8 a b c d ∧ Formula10 a b c d ∧ MediumMetric25 a b c d ∧ MediumStrip a b c d ∧ Medium8 a b c d ∧ Medium15 a b c d ∧ Offset137 a b c d ∧ Offset140 a b c d ∧ Medium23 a b c d ∧ Medium28 a b c d ∧ Middle22 a b c d ∧ Medium17 a b c d ∧ Medium27 a b c d ∧ Medium29 a b c d ∧ Medium32 a b c d ∧ Medium760 a b c d ∧ Medium990 a b c d

def ContactTests (a b c d : ℝ) : Prop :=
  ContactPair a b c d ∧ ContactTrap a b c d ∧ ContactBridge a b c d ∧ Renewed a b c d ∧ EarlyRenewal a b c d

def PeakTests (a b c d : ℝ) : Prop :=
  PeakPair a b c d ∧ Peak29 a b c d ∧ Peak760 a b c d ∧ Peak32 a b c d

def Further (a b c d : ℝ) : Prop :=
  ContactTests a b c d ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a c)+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b c)+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic b d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic c d)+(atlasHarmonic a d)+(atlasHarmonic b d)

def CrossCase (a b c d : ℝ) : Prop :=
  ContactTests a b c d ∨ CrossTests a b c d ∨ (81/152)*(a+b+c+d) < d ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a c)+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b c)+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d)

def MediumCase (a b c d : ℝ) : Prop :=
  ContactTests a b c d ∨ MediumTests a b c d ∨ (81/152)*(a+b+c+d) < d ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a c)+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b c)+(atlasHarmonic a d)+(atlasHarmonic d d)

def BC (a b c d : ℝ) : Prop :=
  ContactTests a b c d ∨ (81/152)*(a+b+c+d) < d ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a c)+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < c/2+2*atlasHarmonic a c+d/2 ∨ (81/152)*(a+b+c+d) < c+d/2 ∨ (81/152)*(a+b+c+d) < c/2+2*atlasHarmonic c d+atlasHarmonic a d ∨ (81/152)*(a+b+c+d) < c/2+d/2+atlasHarmonic a d

def AbsentBoard (a b c d : ℝ) : Prop :=
  ContactTests a b c d ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a c)+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a d)+(atlasHarmonic b d)+(atlasHarmonic c d) ∨ 6*((81/152)*(a+b+c+d)) < 19*a ∨ 8*((81/152)*(a+b+c+d)) < 19*c ∨ 16*((81/152)*(a+b+c+d)) < 19*d

def Silence (a b c d : ℝ) : Prop :=
  ContactTests a b c d ∨ (81/152)*(a+b+c+d) < d ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b c)+(atlasHarmonic a d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < d/2+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic b d)+(atlasHarmonic a d)+(atlasHarmonic c d) ∨ (81/152)*(a+b+c+d) < 4*a ∨ 2*((81/152)*(a+b+c+d)) < 4*a+b+c+d

def Pinned (a b c d : ℝ) : Prop :=
  ContactTests a b c d ∨ MediumTests a b c d ∨ (81/152)*(a+b+c+d) < d ∨ (81/152)*(a+b+c+d) < 2*c ∨ 2*((81/152)*(a+b+c+d)) < a+2*c+d ∨ (81/152)*(a+b+c+d) < c/2+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ (81/152)*(a+b+c+d) < 2*(atlasHarmonic a c)+(atlasHarmonic b d)+(atlasHarmonic d d) ∨ PeakTests a b c d

private def rows0 (a b c d : ℝ) : Array Prop :=
  #[False,
    0 ≤ 1*a,
    0 ≤ (-1)*a + 1*b,
    0 ≤ (-1)*b + 1*c,
    0 ≤ (-1)*c + 1*d,
    0 ≤ 1*a + 1*b + (-4)*(atlasHarmonic a b),
    0 ≤ 49*a + 25*b + (-144)*(atlasHarmonic a b),
    0 ≤ 4*a + 1*b + (-9)*(atlasHarmonic a b),
    0 ≤ 784*a + 361*b + (-2209)*(atlasHarmonic a b),
    0 ≤ 64*a + 25*b + (-169)*(atlasHarmonic a b),
    0 ≤ 1*a + 1*c + (-4)*(atlasHarmonic a c),
    0 ≤ 81*a + 49*c + (-256)*(atlasHarmonic a c),
    0 ≤ 64*a + 25*c + (-169)*(atlasHarmonic a c),
    0 ≤ 49*a + 25*d + (-144)*(atlasHarmonic a d),
    0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d),
    0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d),
    0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d),
    0 ≤ 121*a + 1*d + (-144)*(atlasHarmonic a d),
    0 ≤ 1*a + (-1)*(atlasHarmonic a d),
    0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d),
    0 ≤ 289*a + 49*d + (-576)*(atlasHarmonic a d),
    0 ≤ 169*a + 25*d + (-324)*(atlasHarmonic a d),
    0 ≤ 196*a + 25*d + (-361)*(atlasHarmonic a d),
    0 ≤ 361*a + 25*d + (-576)*(atlasHarmonic a d)]

private def rows1 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 441*a + 25*d + (-676)*(atlasHarmonic a d),
    0 ≤ 256*a + 9*d + (-361)*(atlasHarmonic a d),
    0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d),
    0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d),
    0 ≤ 729*a + 16*d + (-961)*(atlasHarmonic a d),
    0 ≤ 3025*a + 64*d + (-3969)*(atlasHarmonic a d),
    0 ≤ 4096*a + 81*d + (-5329)*(atlasHarmonic a d),
    0 ≤ 484*a + 9*d + (-625)*(atlasHarmonic a d),
    0 ≤ 1369*a + 25*d + (-1764)*(atlasHarmonic a d),
    0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d),
    0 ≤ 2209*a + 36*d + (-2809)*(atlasHarmonic a d),
    0 ≤ 7629847801*a + 119224561*d + (-9656599824)*(atlasHarmonic a d),
    0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d),
    0 ≤ 729*a + 4*d + (-841)*(atlasHarmonic a d),
    0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c),
    0 ≤ 49*b + 25*c + (-144)*(atlasHarmonic b c),
    0 ≤ 4*b + 1*c + (-9)*(atlasHarmonic b c),
    0 ≤ 225*b + 196*c + (-841)*(atlasHarmonic b c),
    0 ≤ 225*b + 169*c + (-784)*(atlasHarmonic b c),
    0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d),
    0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d),
    0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d),
    0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d),
    0 ≤ 36*b + 25*d + (-121)*(atlasHarmonic b d)]

private def rows2 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d),
    0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d),
    0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d),
    0 ≤ 324*b + 121*d + (-841)*(atlasHarmonic b d),
    0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d),
    0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d),
    0 ≤ 361*b + 81*d + (-784)*(atlasHarmonic b d),
    0 ≤ 961*b + 196*d + (-2025)*(atlasHarmonic b d),
    0 ≤ 1089*b + 196*d + (-2209)*(atlasHarmonic b d),
    0 ≤ 484*b + 81*d + (-961)*(atlasHarmonic b d),
    0 ≤ 25*b + 4*d + (-49)*(atlasHarmonic b d),
    0 ≤ 1156*b + 169*d + (-2209)*(atlasHarmonic b d),
    0 ≤ 900*b + 121*d + (-1681)*(atlasHarmonic b d),
    0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d),
    0 ≤ 361*b + 25*d + (-576)*(atlasHarmonic b d),
    0 ≤ 16*b + 1*d + (-25)*(atlasHarmonic b d),
    0 ≤ 225*b + 4*d + (-289)*(atlasHarmonic b d),
    0 ≤ 1681*b + 25*d + (-2116)*(atlasHarmonic b d),
    0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d),
    0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d),
    0 ≤ 25*c + 1*d + (-36)*(atlasHarmonic c d),
    0 ≤ 36*c + 25*d + (-121)*(atlasHarmonic c d),
    0 ≤ 784*c + 361*d + (-2209)*(atlasHarmonic c d),
    0 ≤ 9*c + 4*d + (-25)*(atlasHarmonic c d)]

private def rows3 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 289*c + 121*d + (-784)*(atlasHarmonic c d),
    0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d),
    0 ≤ 729*c + 256*d + (-1849)*(atlasHarmonic c d),
    0 ≤ 841*c + 289*d + (-2116)*(atlasHarmonic c d),
    0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d),
    0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d),
    0 ≤ 7225*c + 1764*d + (-16129)*(atlasHarmonic c d),
    0 ≤ 961*c + 225*d + (-2116)*(atlasHarmonic c d),
    0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d),
    0 ≤ 150945796*c + 16769025*d + (-268337161)*(atlasHarmonic c d),
    0 ≤ 576*c + 49*d + (-961)*(atlasHarmonic c d),
    0 ≤ 16*c + 1*d + (-25)*(atlasHarmonic c d),
    0 ≤ 121*c + 16*d + (-225)*(atlasHarmonic c d),
    0 ≤ 5*d + (-9)*(atlasHarmonic d d),
    0 ≤ 1*d + (-2)*(atlasHarmonic d d),
    0 ≤ (-679)*a + 81*b + 81*c + 81*d,
    0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic d d),
    0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d),
    0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d),
    0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d),
    0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d),
    0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d),
    0 ≤ 81*a + 81*b + (-147)*c + 5*d,
    0 ≤ (-907)*a + 5*b + 5*c + 5*d]

private def rows4 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ (-1)*a,
    0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d),
    0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d),
    0 ≤ 1*a + (-2)*c + 1*d,
    0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d),
    0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d),
    0 ≤ 81*a + (-71)*b + 5*c + 5*d,
    CrossTests a b c d,
    0 ≤ 9*a + (-2)*d,
    0 ≤ 81*a + 81*b + 81*c + (-71)*d,
    0 ≤ (-18)*a + 1*b + 1*c + 1*d,
    0 ≤ 81*a + 5*b + 5*c + 5*d,
    0 ≤ 81*a + (-33)*b + 5*c + 5*d,
    0 ≤ 243*a + 243*b + 243*c + (-289)*d,
    0 ≤ (-517)*a + 243*b + 15*c + 243*d,
    0 ≤ 243*a + 243*b + 15*c + (-61)*d,
    0 ≤ (-441)*a + (-137)*b + 15*c + 243*d,
    0 ≤ 243*a + (-137)*b + 15*c + 15*d,
    0 ≤ 9*a + 9*b + 9*c + (-10)*d,
    0 ≤ (-166)*a + 81*b + 5*c + 81*d,
    0 ≤ 81*a + 81*b + 5*c + (-14)*d,
    0 ≤ (-147)*a + (-52)*b + 5*c + 81*d,
    0 ≤ 81*a + (-52)*b + 5*c + 5*d,
    0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)]

private def rows5 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 2025*a + 2025*b + 2025*c + (-939)*d + (-4636)*(atlasHarmonic b d),
    0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic a d),
    0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4636)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 2025*c + 961*d + (-7600)*(atlasHarmonic a d) + (-4636)*(atlasHarmonic b d),
    0 ≤ 35*a + (-8)*d,
    0 ≤ (-341)*a + 20*b + 20*c + 20*d,
    0 ≤ 162*a + (-85)*b + 10*c + 10*d,
    0 ≤ 39*a + (-8)*d,
    0 ≤ (-417)*a + 20*b + 20*c + 20*d,
    0 ≤ 162*a + (-9)*b + 10*c + 10*d,
    0 ≤ 4*a + (-1)*d,
    0 ≤ (-71)*a + 5*b + 5*c + 5*d,
    0 ≤ 648*a + 648*b + 648*c + (-701)*d,
    0 ≤ 648*a + 648*b + 40*c + (-93)*d,
    0 ≤ 648*a + (-435)*b + 40*c + 40*d,
    MediumTests a b c d,
    0 ≤ (-125)*a + 27*b + 27*c + 27*d,
    0 ≤ 81*a + 81*b + (-223)*c + 81*d,
    0 ≤ 27*a + 27*b + 27*c + (-49)*d,
    0 ≤ 324*a + 324*b + 20*c + 20*d + (-703)*(atlasHarmonic a d),
    0 ≤ 324*a + 324*b + 324*c + (-189)*d + (-703)*(atlasHarmonic a d),
    0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d),
    0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d),
    0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)]

private def rows6 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 729*a + 729*b + 45*c + 45*d + (-1634)*(atlasHarmonic a d),
    0 ≤ 729*a + 729*b + 729*c + (-373)*d + (-1634)*(atlasHarmonic a d),
    0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d),
    0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d),
    0 ≤ 567*a + 567*b + 35*c + 35*d + (-1216)*(atlasHarmonic a d),
    0 ≤ 567*a + 567*b + 567*c + (-345)*d + (-1216)*(atlasHarmonic a d),
    0 ≤ 567*a + 567*b + 35*c + 567*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d),
    0 ≤ 567*a + 567*b + 567*c + 187*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d),
    0 ≤ 729*a + 729*b + 45*c + 45*d + (-1520)*(atlasHarmonic a d),
    0 ≤ 729*a + 729*b + 729*c + (-487)*d + (-1520)*(atlasHarmonic a d),
    0 ≤ 729*a + 729*b + 45*c + 729*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d),
    0 ≤ 729*a + 729*b + 729*c + 197*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d),
    0 ≤ (-394)*a + 81*b + 81*c + 81*d,
    0 ≤ 243*a + 243*b + (-707)*c + 243*d,
    0 ≤ 729*a + 729*b + 729*c + (-1171)*d,
    0 ≤ 729*a + 169*d + (-1600)*(atlasHarmonic a d),
    0 ≤ 961*a + 81*d + (-1600)*(atlasHarmonic a d),
    0 ≤ 1521*a + 1*d + (-1600)*(atlasHarmonic a d),
    0 ≤ 121*b + 81*d + (-400)*(atlasHarmonic b d),
    0 ≤ 9*b + 4*d + (-25)*(atlasHarmonic b d),
    0 ≤ 961*b + 81*d + (-1600)*(atlasHarmonic b d),
    0 ≤ 1089*b + 49*d + (-1600)*(atlasHarmonic b d),
    0 ≤ 121*c + 81*d + (-400)*(atlasHarmonic c d),
    0 ≤ 529*c + 289*d + (-1600)*(atlasHarmonic c d)]

private def rows7 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 25*c + 9*d + (-64)*(atlasHarmonic c d),
    0 ≤ 5*a + 5*b + 81*c + (-71)*d,
    0 ≤ 81*a + (-527)*b + 81*c + 81*d,
    0 ≤ 81*a + (-223)*b + 81*c + 5*d,
    0 ≤ (-375)*a + (-299)*b + 81*c + 81*d,
    0 ≤ (-375)*a + (-147)*b + 81*c + 5*d,
    0 ≤ (-75)*a + 1*b + 1*c + 1*d,
    0 ≤ (-375)*a + 81*b + 81*c + (-71)*d,
    ContactTests a b c d,
    0 ≤ 81*a + 5*b + 81*c + 81*d + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d),
    0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d),
    0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c),
    0 ≤ 81*a + 81*b + 81*c + 81*d + (-456)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d),
    0 ≤ 81*a + 5*b + 81*c + 5*d + (-152)*(atlasHarmonic c d),
    0 ≤ 81*a + 5*b + 81*c + 81*d + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d),
    0 ≤ (-223)*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic c d),
    0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d),
    0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d),
    0 ≤ 81*a + (-147)*b + 81*c + 81*d + (-152)*(atlasHarmonic c d),
    0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d),
    0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic b d),
    0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d),
    0 ≤ 81*a + 81*b + 5*c + 5*d + (-304)*(atlasHarmonic a c),
    0 ≤ 81*a + 81*b + (-71)*c + 5*d]

private def rows8 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic c d),
    0 ≤ 81*a + 81*b + 5*c + 5*d + (-152)*(atlasHarmonic a d),
    0 ≤ 529*b + 289*d + (-1600)*(atlasHarmonic b d),
    0 ≤ 50*a + (-11)*d,
    0 ≤ (-232)*a + 15*b + 15*c + 15*d,
    0 ≤ 243*a + 243*b + 243*c + (-251)*d,
    0 ≤ 243*a + 243*b + 15*c + (-23)*d,
    0 ≤ 243*a + (-156)*b + 15*c + 34*d,
    0 ≤ 81*a + 5*b + (-71)*c + 5*d,
    0 ≤ (-2625)*a + 567*b + (-953)*c + 567*d,
    0 ≤ (-3375)*a + 729*b + 729*c + (-791)*d,
    0 ≤ (-1201)*a + 243*b + 243*c + 243*d,
    0 ≤ 81*a + 81*b + (-280)*c + 81*d,
    0 ≤ 162*a + 162*b + 162*c + (-199)*d,
    0 ≤ (-527)*a + 81*b + 81*c + 81*d,
    0 ≤ 243*a + 243*b + 243*c + (-365)*d,
    0 ≤ (-163)*a + 27*b + 27*c + 27*d,
    0 ≤ 27*a + 27*b + (-68)*c + 27*d,
    0 ≤ (-983)*a + 81*b + 81*c + 81*d,
    0 ≤ 81*a + (-451)*b + 81*c + 81*d,
    0 ≤ 81*a + 81*b + (-185)*c + 81*d,
    0 ≤ (-750)*a + (-617)*b + 162*c + 162*d,
    0 ≤ (-2625)*a + 567*b + (-991)*c + 567*d,
    0 ≤ (-375)*a + 81*b + 81*c + (-83)*d]

private def rows9 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 5*a + 81*b + (-71)*c + 5*d,
    0 ≤ (-70223)*a + 11097*b + 11097*c + 11097*d,
    0 ≤ 4131*a + (-12133)*b + 4131*c + 4131*d,
    0 ≤ 21141*a + 21141*b + (-60179)*c + 21141*d,
    0 ≤ 1539*a + 1539*b + 1539*c + (-2741)*d,
    0 ≤ (-3499)*a + 567*b + 567*c + 567*d,
    0 ≤ 2025*a + (-6107)*b + 2025*c + 2025*d,
    0 ≤ 1053*a + 1053*b + (-3013)*c + 1053*d,
    0 ≤ 729*a + 729*b + 729*c + (-1304)*d,
    0 ≤ 9*a + 1*c + (-16)*(atlasHarmonic a c),
    0 ≤ 25*b + 9*c + (-64)*(atlasHarmonic b c),
    0 ≤ 169*c + 49*d + (-400)*(atlasHarmonic c d),
    0 ≤ (-223)*a + 5*b + 5*c + 5*d,
    PeakTests a b c d,
    0 ≤ (-1505)*a + 243*b + 243*c + 243*d,
    0 ≤ 243*a + 243*b + (-631)*c + 243*d,
    0 ≤ 162*a + 162*b + 162*c + (-275)*d,
    0 ≤ (-451)*a + 81*b + 81*c + 81*d,
    0 ≤ 405*a + 405*b + 405*c + (-659)*d,
    0 ≤ (-1135)*a + 81*b + 81*c + 81*d,
    0 ≤ 243*a + (-973)*b + 243*c + 243*d,
    0 ≤ 405*a + 405*b + (-811)*c + 405*d,
    0 ≤ 567*a + 567*b + 567*c + (-649)*d,
    0 ≤ (-19039)*a + 1215*b + 1215*c + 1215*d]

private def rows10 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 6075*a + (-34433)*b + 6075*c + 6075*d,
    0 ≤ 12555*a + 12555*b + (-27953)*c + 12555*d,
    0 ≤ 10125*a + 10125*b + 10125*c + (-10129)*d,
    0 ≤ (-289)*a + 243*b + 243*c + (-213)*d,
    0 ≤ 81*a + 43*b + 43*c + (-71)*d,
    0 ≤ 15*a + 15*b + 15*c + (-23)*d,
    0 ≤ (-907)*a + 81*b + 81*c + 81*d,
    0 ≤ 81*a + (-413)*b + 81*c + 81*d,
    0 ≤ 81*a + 81*b + (-166)*c + 81*d,
    0 ≤ (-1429)*a + 243*b + 243*c + 243*d,
    0 ≤ 405*a + (-1267)*b + 405*c + 405*d,
    0 ≤ 243*a + 243*b + (-593)*c + 243*d,
    0 ≤ 81*a + 81*b + 81*c + (-128)*d,
    0 ≤ 25*b + 16*c + (-81)*(atlasHarmonic b c),
    0 ≤ (-25409)*a + 1647*b + 1647*c + 1647*d,
    0 ≤ 4293*a + (-22763)*b + 4293*c + 4293*d,
    0 ≤ 8505*a + 8505*b + (-18551)*c + 8505*d,
    0 ≤ 6777*a + 6777*b + 6777*c + (-6751)*d,
    0 ≤ 1369*a + 144*d + (-2401)*(atlasHarmonic a d),
    0 ≤ 1849*b + 289*d + (-3600)*(atlasHarmonic b d),
    0 ≤ 225*c + 49*d + (-484)*(atlasHarmonic c d),
    0 ≤ 49*a + 25*c + (-144)*(atlasHarmonic a c),
    0 ≤ 289*b + 36*d + (-529)*(atlasHarmonic b d),
    0 ≤ (-565)*a + 81*b + 81*c + 81*d]

private def rows11 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 81*a + (-242)*b + 81*c + 81*d,
    0 ≤ 81*a + 81*b + (-242)*c + 81*d,
    0 ≤ 567*a + 567*b + 567*c + (-725)*d,
    0 ≤ (-16)*a + 3*b + 3*c + 3*d,
    0 ≤ 9*a + (-29)*b + 9*c + 9*d,
    0 ≤ 21*a + 21*b + (-55)*c + 21*d,
    0 ≤ (-1021)*a + 81*b + 81*c + 81*d,
    0 ≤ 567*a + (-1637)*b + 567*c + 567*d,
    0 ≤ 567*a + 567*b + (-1637)*c + 567*d,
    0 ≤ 243*a + 243*b + 243*c + (-308)*d,
    0 ≤ 81*a + (-223)*b + 81*c + 81*d,
    0 ≤ 1053*a + 1053*b + 1053*c + (-1379)*d,
    0 ≤ 40*a + (-9)*d,
    0 ≤ (-791)*a + 45*b + 45*c + 45*d,
    0 ≤ 729*a + (-335)*b + 45*c + 45*d,
    0 ≤ (-869)*a + 81*b + 81*c + 81*d,
    0 ≤ 81*a + (-394)*b + 81*c + 81*d,
    0 ≤ 567*a + 567*b + (-1333)*c + 567*d,
    0 ≤ 243*a + 243*b + 243*c + (-232)*d,
    0 ≤ (-35)*a + 3*b + 3*c + 3*d,
    0 ≤ 3*a + (-16)*b + 3*c + 3*d,
    0 ≤ 6*a + 6*b + (-13)*c + 6*d,
    0 ≤ 39*a + 39*b + 39*c + (-37)*d,
    0 ≤ 729*a + 729*b + (-1399)*c + 729*d]

private def rows12 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 1053*a + 1053*b + 1053*c + (-1075)*d,
    0 ≤ (-1211)*a + 81*b + 81*c + 81*d,
    0 ≤ 243*a + (-1049)*b + 243*c + 243*d,
    0 ≤ 405*a + 405*b + (-887)*c + 405*d,
    0 ≤ 162*a + 162*b + 162*c + (-161)*d,
    0 ≤ (-4)*a + 3*b,
    0 ≤ 81*a + 5*b + 81*c + 5*d + (-304)*(atlasHarmonic b c),
    0 ≤ 243*a + 243*b + 243*c + 15*d + (-1292)*(atlasHarmonic b c),
    0 ≤ 243*a + 243*b + 243*c + 243*d + (-1292)*(atlasHarmonic b d) + (-456)*(atlasHarmonic c d),
    0 ≤ 81*a + 81*b + (-71)*c + 81*d + (-304)*(atlasHarmonic b c),
    0 ≤ 27*a + 27*b + (-49)*c + 27*d,
    0 ≤ 81*a + 81*b + 5*c + 5*d + (-152)*(atlasHarmonic b c),
    0 ≤ 405*a + 405*b + 25*c + 25*d + (-893)*(atlasHarmonic b d),
    0 ≤ 405*a + 405*b + 405*c + (-222)*d + (-893)*(atlasHarmonic b d),
    0 ≤ 405*a + 405*b + 25*c + 405*d + (-1520)*(atlasHarmonic a d) + (-893)*(atlasHarmonic b d),
    0 ≤ 405*a + 405*b + 405*c + 158*d + (-1520)*(atlasHarmonic a d) + (-893)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4332)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 2025*c + (-1243)*d + (-4332)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4332)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 2025*c + 657*d + (-7600)*(atlasHarmonic a d) + (-4332)*(atlasHarmonic b d),
    0 ≤ 100*a + 49*c + (-289)*(atlasHarmonic a c),
    0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c),
    0 ≤ 729*b + 16*d + (-961)*(atlasHarmonic b d),
    0 ≤ 196*c + 9*d + (-289)*(atlasHarmonic c d)]

private def rows13 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d),
    0 ≤ 361*b + 100*d + (-841)*(atlasHarmonic b d),
    0 ≤ 361*c + 100*d + (-841)*(atlasHarmonic c d),
    0 ≤ 361*a + 64*d + (-729)*(atlasHarmonic a d),
    0 ≤ 144*b + 121*c + (-529)*(atlasHarmonic b c),
    0 ≤ 169*a + 121*b + (-576)*(atlasHarmonic a b),
    0 ≤ 144*a + 25*d + (-289)*(atlasHarmonic a d),
    0 ≤ 625*b + 529*c + (-2304)*(atlasHarmonic b c),
    0 ≤ 2601*b + 625*d + (-5776)*(atlasHarmonic b d),
    0 ≤ 1849*c + 529*d + (-4356)*(atlasHarmonic c d),
    0 ≤ (-329)*a + 27*b + 27*c + 27*d,
    0 ≤ 3321*a + (-10207)*b + 3321*c + 3321*d,
    0 ≤ 3321*a + 3321*b + (-10207)*c + 3321*d,
    0 ≤ 11961*a + 11961*b + 11961*c + (-15095)*d,
    0 ≤ (-24383)*a + 2673*b + 2673*c + 2673*d,
    0 ≤ 6291*a + (-20765)*b + 6291*c + 6291*d,
    0 ≤ 6291*a + 6291*b + (-20765)*c + 6291*d,
    0 ≤ 11907*a + 11907*b + 11907*c + (-15149)*d,
    0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 2025*c + (-996)*d + (-4579)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4579)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 2025*c + 904*d + (-7600)*(atlasHarmonic a d) + (-4579)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4522)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 2025*c + (-1053)*d + (-4522)*(atlasHarmonic b d)]

private def rows14 (a b c d : ℝ) : Array Prop :=
  #[0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4522)*(atlasHarmonic b d),
    0 ≤ 2025*a + 2025*b + 2025*c + 847*d + (-7600)*(atlasHarmonic a d) + (-4522)*(atlasHarmonic b d),
    0 ≤ (-7)*a + 5*b,
    0 ≤ 405*a + 405*b + 405*c + 25*d + (-2128)*(atlasHarmonic b c),
    0 ≤ 405*a + 405*b + 405*c + 405*d + (-2128)*(atlasHarmonic b d) + (-760)*(atlasHarmonic c d)]

private def interpret (a b c d : ℝ) (i : ℕ) : Prop :=
  let blocks := #[rows0 a b c d,rows1 a b c d,rows2 a b c d,rows3 a b c d,rows4 a b c d,rows5 a b c d,rows6 a b c d,rows7 a b c d,rows8 a b c d,rows9 a b c d,rows10 a b c d,rows11 a b c d,rows12 a b c d,rows13 a b c d,rows14 a b c d]
  (blocks[i/24]!)[i%24]!

set_option maxHeartbeats 0 in
private theorem cert1 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c1 (interpret a b c d) := by
  change (0 ≤ (-1)*a + 1*b)
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [hab]

set_option maxHeartbeats 0 in
private theorem cert2 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c2 (interpret a b c d) := by
  change (0 ≤ (-1)*b + 1*c)
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [hbc]

set_option maxHeartbeats 0 in
private theorem cert3 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c3 (interpret a b c d) := by
  change (0 ≤ (-1)*c + 1*d)
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [hcd]

set_option maxHeartbeats 0 in
private theorem cert4 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c4 (interpret a b c d) := by
  change (0 ≤ 1*a + 1*b + (-4)*(atlasHarmonic a b))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a b (1/2:ℝ) ha hb]

set_option maxHeartbeats 0 in
private theorem cert5 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c5 (interpret a b c d) := by
  change (0 ≤ 49*a + 25*b + (-144)*(atlasHarmonic a b))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a b (7/12:ℝ) ha hb]

set_option maxHeartbeats 0 in
private theorem cert6 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c6 (interpret a b c d) := by
  change (0 ≤ 4*a + 1*b + (-9)*(atlasHarmonic a b))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a b (2/3:ℝ) ha hb]

set_option maxHeartbeats 0 in
private theorem cert7 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c7 (interpret a b c d) := by
  change (0 ≤ 784*a + 361*b + (-2209)*(atlasHarmonic a b))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a b (28/47:ℝ) ha hb]

set_option maxHeartbeats 0 in
private theorem cert8 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c8 (interpret a b c d) := by
  change (0 ≤ 64*a + 25*b + (-169)*(atlasHarmonic a b))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a b (8/13:ℝ) ha hb]

set_option maxHeartbeats 0 in
private theorem cert10 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c10 (interpret a b c d) := by
  change (0 ≤ 81*a + 49*c + (-256)*(atlasHarmonic a c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a c (9/16:ℝ) ha hc]

set_option maxHeartbeats 0 in
private theorem cert11 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c11 (interpret a b c d) := by
  change (0 ≤ 64*a + 25*c + (-169)*(atlasHarmonic a c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a c (8/13:ℝ) ha hc]

set_option maxHeartbeats 0 in
private theorem cert12 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c12 (interpret a b c d) := by
  change (0 ≤ 49*a + 25*d + (-144)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (7/12:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert13 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c13 (interpret a b c d) := by
  change (0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (2/3:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert14 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c14 (interpret a b c d) := by
  change (0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (3/4:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert15 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c15 (interpret a b c d) := by
  change (0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (5/6:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert16 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c16 (interpret a b c d) := by
  change (0 ≤ 121*a + 1*d + (-144)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (11/12:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert17 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c17 (interpret a b c d) := by
  change (0 ≤ 1*a + (-1)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d 1 ha hd]

set_option maxHeartbeats 0 in
private theorem cert18 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c18 (interpret a b c d) := by
  change (0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (16/23:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert19 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c19 (interpret a b c d) := by
  change (0 ≤ 289*a + 49*d + (-576)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (17/24:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert20 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c20 (interpret a b c d) := by
  change (0 ≤ 169*a + 25*d + (-324)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (13/18:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert21 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c21 (interpret a b c d) := by
  change (0 ≤ 196*a + 25*d + (-361)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (14/19:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert22 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c22 (interpret a b c d) := by
  change (0 ≤ 361*a + 25*d + (-576)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (19/24:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert23 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c23 (interpret a b c d) := by
  change (0 ≤ 441*a + 25*d + (-676)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (21/26:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert24 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c24 (interpret a b c d) := by
  change (0 ≤ 256*a + 9*d + (-361)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (16/19:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert25 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c25 (interpret a b c d) := by
  change (0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (6/7:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert26 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c26 (interpret a b c d) := by
  change (0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (13/15:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert27 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c27 (interpret a b c d) := by
  change (0 ≤ 729*a + 16*d + (-961)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (27/31:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert28 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c28 (interpret a b c d) := by
  change (0 ≤ 3025*a + 64*d + (-3969)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (55/63:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert29 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c29 (interpret a b c d) := by
  change (0 ≤ 4096*a + 81*d + (-5329)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (64/73:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert30 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c30 (interpret a b c d) := by
  change (0 ≤ 484*a + 9*d + (-625)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (22/25:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert31 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c31 (interpret a b c d) := by
  change (0 ≤ 1369*a + 25*d + (-1764)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (37/42:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert32 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c32 (interpret a b c d) := by
  change (0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (191/216:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert33 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c33 (interpret a b c d) := by
  change (0 ≤ 2209*a + 36*d + (-2809)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (47/53:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert34 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c34 (interpret a b c d) := by
  change (0 ≤ 7629847801*a + 119224561*d + (-9656599824)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (87349/98268:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert35 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c35 (interpret a b c d) := by
  change (0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (17/19:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert36 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c36 (interpret a b c d) := by
  change (0 ≤ 729*a + 4*d + (-841)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (27/29:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert37 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c37 (interpret a b c d) := by
  change (0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b c (1/2:ℝ) hb hc]

set_option maxHeartbeats 0 in
private theorem cert38 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c38 (interpret a b c d) := by
  change (0 ≤ 49*b + 25*c + (-144)*(atlasHarmonic b c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b c (7/12:ℝ) hb hc]

set_option maxHeartbeats 0 in
private theorem cert39 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c39 (interpret a b c d) := by
  change (0 ≤ 4*b + 1*c + (-9)*(atlasHarmonic b c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b c (2/3:ℝ) hb hc]

set_option maxHeartbeats 0 in
private theorem cert40 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c40 (interpret a b c d) := by
  change (0 ≤ 225*b + 196*c + (-841)*(atlasHarmonic b c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b c (15/29:ℝ) hb hc]

set_option maxHeartbeats 0 in
private theorem cert41 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c41 (interpret a b c d) := by
  change (0 ≤ 225*b + 169*c + (-784)*(atlasHarmonic b c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b c (15/28:ℝ) hb hc]

set_option maxHeartbeats 0 in
private theorem cert42 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c42 (interpret a b c d) := by
  change (0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (7/12:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert43 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c43 (interpret a b c d) := by
  change (0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (2/3:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert44 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c44 (interpret a b c d) := by
  change (0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (3/4:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert45 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c45 (interpret a b c d) := by
  change (0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (5/6:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert46 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c46 (interpret a b c d) := by
  change (0 ≤ 36*b + 25*d + (-121)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (6/11:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert47 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c47 (interpret a b c d) := by
  change (0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (28/47:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert48 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c48 (interpret a b c d) := by
  change (0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (17/28:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert49 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c49 (interpret a b c d) := by
  change (0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (19/31:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert50 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c50 (interpret a b c d) := by
  change (0 ≤ 324*b + 121*d + (-841)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (18/29:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert51 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c51 (interpret a b c d) := by
  change (0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (5/8:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert52 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c52 (interpret a b c d) := by
  change (0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (11/17:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert53 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c53 (interpret a b c d) := by
  change (0 ≤ 361*b + 81*d + (-784)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (19/28:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert54 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c54 (interpret a b c d) := by
  change (0 ≤ 961*b + 196*d + (-2025)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (31/45:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert55 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c55 (interpret a b c d) := by
  change (0 ≤ 1089*b + 196*d + (-2209)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (33/47:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert57 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c57 (interpret a b c d) := by
  change (0 ≤ 25*b + 4*d + (-49)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (5/7:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert58 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c58 (interpret a b c d) := by
  change (0 ≤ 1156*b + 169*d + (-2209)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (34/47:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert59 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c59 (interpret a b c d) := by
  change (0 ≤ 900*b + 121*d + (-1681)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (30/41:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert60 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c60 (interpret a b c d) := by
  change (0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (7/9:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert61 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c61 (interpret a b c d) := by
  change (0 ≤ 361*b + 25*d + (-576)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (19/24:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert62 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c62 (interpret a b c d) := by
  change (0 ≤ 16*b + 1*d + (-25)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (4/5:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert63 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c63 (interpret a b c d) := by
  change (0 ≤ 225*b + 4*d + (-289)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (15/17:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert64 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c64 (interpret a b c d) := by
  change (0 ≤ 1681*b + 25*d + (-2116)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (41/46:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert65 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c65 (interpret a b c d) := by
  change (0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (7/12:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert66 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c66 (interpret a b c d) := by
  change (0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (2/3:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert67 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c67 (interpret a b c d) := by
  change (0 ≤ 25*c + 1*d + (-36)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (5/6:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert68 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c68 (interpret a b c d) := by
  change (0 ≤ 36*c + 25*d + (-121)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (6/11:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert69 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c69 (interpret a b c d) := by
  change (0 ≤ 784*c + 361*d + (-2209)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (28/47:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert70 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c70 (interpret a b c d) := by
  change (0 ≤ 9*c + 4*d + (-25)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (3/5:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert71 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c71 (interpret a b c d) := by
  change (0 ≤ 289*c + 121*d + (-784)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (17/28:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert72 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c72 (interpret a b c d) := by
  change (0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (8/13:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert73 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c73 (interpret a b c d) := by
  change (0 ≤ 729*c + 256*d + (-1849)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (27/43:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert74 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c74 (interpret a b c d) := by
  change (0 ≤ 841*c + 289*d + (-2116)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (29/46:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert75 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c75 (interpret a b c d) := by
  change (0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (7/11:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert76 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c76 (interpret a b c d) := by
  change (0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (57/88:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert77 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c77 (interpret a b c d) := by
  change (0 ≤ 7225*c + 1764*d + (-16129)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (85/127:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert78 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c78 (interpret a b c d) := by
  change (0 ≤ 961*c + 225*d + (-2116)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (31/46:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert79 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c79 (interpret a b c d) := by
  change (0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (9/13:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert81 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c81 (interpret a b c d) := by
  change (0 ≤ 576*c + 49*d + (-961)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (24/31:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert82 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c82 (interpret a b c d) := by
  change (0 ≤ 16*c + 1*d + (-25)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (4/5:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert83 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c83 (interpret a b c d) := by
  change (0 ≤ 121*c + 16*d + (-225)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (11/15:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert84 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c84 (interpret a b c d) := by
  change (0 ≤ 5*d + (-9)*(atlasHarmonic d d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent d d (1/3:ℝ) hd hd]

set_option maxHeartbeats 0 in
private theorem cert85 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c85 (interpret a b c d) := by
  change (0 ≤ 1*d + (-2)*(atlasHarmonic d d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent d d (1/2:ℝ) hd hd]

set_option maxHeartbeats 0 in
private theorem cert86 (a b c d : ℝ) (h : SlowVisitor a b c d) : RenewalResolution.c86 (interpret a b c d) := by
  change ¬(0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d))
  rcases h with v | v | v | v | v | v | v
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))

set_option maxHeartbeats 0 in
private theorem cert87 (a b c d : ℝ) (h : ThreeEqual a b c d) : RenewalResolution.c87 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + (-147)*c + 5*d)
  have v := h
  change 2*((81/152)*(a+b+c+d)) < 3*c+d at v
  exact (by linarith only [v])

set_option maxHeartbeats 0 in
private theorem cert89 (a b c d : ℝ) (h : SlowPositive a b c d) : RenewalResolution.c89 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a)
  have v := h
  change 0 < a at v
  exact (by linarith only [v])

set_option maxHeartbeats 0 in
private theorem cert90 (a b c d : ℝ) (h : FastReturn a b c d) : RenewalResolution.c90 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d)
  rcases h with v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))

set_option maxHeartbeats 0 in
private theorem cert91 (a b c d : ℝ) (h : SlowCut a b c d) : RenewalResolution.c91 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d)
  rcases h with v | v | v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))))

set_option maxHeartbeats 0 in
private theorem cert92 (a b c d : ℝ) : RenewalResolution.c92 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ (0 ≤ 9*a + (-2)*d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ ¬(0 ≤ 81*a + 5*b + 5*c + 5*d) ∨ ¬(0 ≤ 81*a + (-33)*b + 5*c + 5*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.1 with v | v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert94 (a b c d : ℝ) : RenewalResolution.c94 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ ¬(0 ≤ (-166)*a + 81*b + 5*c + 81*d) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + (-14)*d) ∨ ¬(0 ≤ (-147)*a + (-52)*b + 5*c + 81*d) ∨ ¬(0 ≤ 81*a + (-52)*b + 5*c + 5*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.1 with v | v | v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert95 (a b c d : ℝ) : RenewalResolution.c95 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 2025*c + (-939)*d + (-4636)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4636)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 2025*c + 961*d + (-7600)*(atlasHarmonic a d) + (-4636)*(atlasHarmonic b d))
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.1 with v | v | v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert96 (a b c d : ℝ) : RenewalResolution.c96 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ 81*a + 5*b + 5*c + 5*d) ∨ (0 ≤ 35*a + (-8)*d) ∨ ¬(0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ ¬(0 ≤ 162*a + (-85)*b + 10*c + 10*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.1 with v | v | v | v | v
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert97 (a b c d : ℝ) : RenewalResolution.c97 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ 81*a + 5*b + 5*c + 5*d) ∨ (0 ≤ 39*a + (-8)*d) ∨ ¬(0 ≤ (-417)*a + 20*b + 20*c + 20*d) ∨ ¬(0 ≤ 162*a + (-9)*b + 10*c + 10*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.1 with v | v | v | v | v
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert98 (a b c d : ℝ) : RenewalResolution.c98 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ (0 ≤ 4*a + (-1)*d) ∨ ¬(0 ≤ (-71)*a + 5*b + 5*c + 5*d) ∨ ¬(0 ≤ 648*a + 648*b + 648*c + (-701)*d) ∨ ¬(0 ≤ 648*a + 648*b + 40*c + (-93)*d) ∨ ¬(0 ≤ 648*a + (-435)*b + 40*c + 40*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.1 with v | v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert99 (a b c d : ℝ) : RenewalResolution.c99 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ (-125)*a + 27*b + 27*c + 27*d) ∨ ¬(0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ ¬(0 ≤ 27*a + 27*b + 27*c + (-49)*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.1 with v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (by linarith only [v]))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert100 (a b c d : ℝ) : RenewalResolution.c100 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(MediumTests a b c d) ∨ ¬(0 ≤ 324*a + 324*b + 20*c + 20*d + (-703)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 324*a + 324*b + 324*c + (-189)*d + (-703)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d))
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.1 with v | v | v | v | v | v
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inr (Or.inl pass))

set_option maxHeartbeats 0 in
private theorem cert101 (a b c d : ℝ) : RenewalResolution.c101 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(MediumTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 729*b + 45*c + 45*d + (-1634)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 729*b + 729*c + (-373)*d + (-1634)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d))
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.1 with v | v | v | v | v | v
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inr (Or.inl pass))

set_option maxHeartbeats 0 in
private theorem cert102 (a b c d : ℝ) : RenewalResolution.c102 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(MediumTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 567*a + 567*b + 35*c + 35*d + (-1216)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 567*a + 567*b + 567*c + (-345)*d + (-1216)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 567*a + 567*b + 35*c + 567*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 567*a + 567*b + 567*c + 187*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d))
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.1 with v | v | v | v | v | v
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inr (Or.inl pass))

set_option maxHeartbeats 0 in
private theorem cert103 (a b c d : ℝ) : RenewalResolution.c103 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(MediumTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 729*b + 45*c + 45*d + (-1520)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 729*b + 729*c + (-487)*d + (-1520)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 729*b + 45*c + 729*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 729*b + 729*c + 197*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d))
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.1 with v | v | v | v | v | v
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inr (Or.inl pass))

set_option maxHeartbeats 0 in
private theorem cert104 (a b c d : ℝ) : RenewalResolution.c104 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ (-394)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ ¬(0 ≤ 729*a + 729*b + 729*c + (-1171)*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.1 with v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (by linarith only [v]))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert105 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c105 (interpret a b c d) := by
  change (0 ≤ 729*a + 169*d + (-1600)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (27/40:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert106 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c106 (interpret a b c d) := by
  change (0 ≤ 961*a + 81*d + (-1600)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (31/40:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert107 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c107 (interpret a b c d) := by
  change (0 ≤ 1521*a + 1*d + (-1600)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (39/40:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert109 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c109 (interpret a b c d) := by
  change (0 ≤ 9*b + 4*d + (-25)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (3/5:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert110 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c110 (interpret a b c d) := by
  change (0 ≤ 961*b + 81*d + (-1600)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (31/40:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert112 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c112 (interpret a b c d) := by
  change (0 ≤ 121*c + 81*d + (-400)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (11/20:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert113 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c113 (interpret a b c d) := by
  change (0 ≤ 529*c + 289*d + (-1600)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (23/40:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert114 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c114 (interpret a b c d) := by
  change (0 ≤ 25*c + 9*d + (-64)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (5/8:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert115 (a b c d : ℝ) (h : Leader a b c d) : RenewalResolution.c115 (interpret a b c d) := by
  change ¬(0 ≤ 5*a + 5*b + 81*c + (-71)*d)
  have v := h
  change 2*((81/152)*(a+b+c+d))-(a+b+c+d) < d-c at v
  exact (by linarith only [v])

set_option maxHeartbeats 0 in
private theorem cert116 (a b c d : ℝ) (h : Third a b c d) : RenewalResolution.c116 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + (-527)*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + (-223)*b + 81*c + 5*d)
  rcases h with v | v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))

set_option maxHeartbeats 0 in
private theorem cert118 (a b c d : ℝ) : RenewalResolution.c118 (interpret a b c d) := by
  change ¬(ContactTests a b c d) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 81*d + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d))
  classical
  by_cases pass : ContactTests a b c d
  · rcases pass.1 with v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (by linarith only [v])))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert119 (a b c d : ℝ) : RenewalResolution.c119 (interpret a b c d) := by
  change ¬(ContactTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-456)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 5*d + (-152)*(atlasHarmonic c d))
  classical
  by_cases pass : ContactTests a b c d
  · rcases pass.2.1 with v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (by linarith only [v]))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert120 (a b c d : ℝ) : RenewalResolution.c120 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(ContactTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 5*d + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 81*d + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d))
  classical
  by_cases pass : ContactTests a b c d
  · rcases pass.2.2.1 with v | v | v | v | v | v | v
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl pass)))))

set_option maxHeartbeats 0 in
private theorem cert121 (a b c d : ℝ) (h : Further a b c d) : RenewalResolution.c121 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (ContactTests a b c d)
  rcases h with v | v | v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr v))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))

set_option maxHeartbeats 0 in
private theorem cert122 (a b c d : ℝ) (h : CrossCase a b c d) : RenewalResolution.c122 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (ContactTests a b c d)
  rcases h with v | v | v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr v))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))

set_option maxHeartbeats 0 in
private theorem cert123 (a b c d : ℝ) (h : MediumCase a b c d) : RenewalResolution.c123 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (MediumTests a b c d) ∨ (ContactTests a b c d)
  rcases h with v | v | v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr v))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))

set_option maxHeartbeats 0 in
private theorem cert124 (a b c d : ℝ) : RenewalResolution.c124 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ (-223)*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d))
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.1 with v | v | v | v | v | v
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inr (Or.inr (Or.inl pass)))

set_option maxHeartbeats 0 in
private theorem cert125 (a b c d : ℝ) : RenewalResolution.c125 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(MediumTests a b c d) ∨ ¬(0 ≤ 81*a + (-147)*b + 81*c + 81*d + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.2.1 with v | v | v | v | v | v | v
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl pass))))

set_option maxHeartbeats 0 in
private theorem cert126 (a b c d : ℝ) (h : BC a b c d) : RenewalResolution.c126 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (ContactTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 5*d + (-304)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 81*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 5*d + (-152)*(atlasHarmonic a d))
  rcases h with v | v | v | v | v | v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))))))))

set_option maxHeartbeats 0 in
private theorem cert127 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c127 (interpret a b c d) := by
  change (0 ≤ 529*b + 289*d + (-1600)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (23/40:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert128 (a b c d : ℝ) : RenewalResolution.c128 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ (0 ≤ 50*a + (-11)*d) ∨ ¬(0 ≤ (-232)*a + 15*b + 15*c + 15*d) ∨ ¬(0 ≤ 243*a + 243*b + 243*c + (-251)*d) ∨ ¬(0 ≤ 243*a + 243*b + 15*c + (-23)*d) ∨ ¬(0 ≤ 243*a + (-156)*b + 15*c + 34*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.1 with v | v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert129 (a b c d : ℝ) (h : Coupled a b c d) : RenewalResolution.c129 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 5*b + (-71)*c + 5*d)
  rcases h with v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))

set_option maxHeartbeats 0 in
private theorem cert132 (a b c d : ℝ) : RenewalResolution.c132 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ ¬(0 ≤ (-527)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 243*a + 243*b + 243*c + (-365)*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.2.2.1 with v | v | v
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inr (by linarith only [v]))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert134 (a b c d : ℝ) : RenewalResolution.c134 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ (-983)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + (-451)*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + 81*b + (-185)*c + 81*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
    · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert136 (a b c d : ℝ) (h : MiddleCut a b c d) : RenewalResolution.c136 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  rcases h with v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))

set_option maxHeartbeats 0 in
private theorem cert139 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c139 (interpret a b c d) := by
  change (0 ≤ 9*a + 1*c + (-16)*(atlasHarmonic a c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a c (3/4:ℝ) ha hc]

set_option maxHeartbeats 0 in
private theorem cert140 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c140 (interpret a b c d) := by
  change (0 ≤ 25*b + 9*c + (-64)*(atlasHarmonic b c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b c (5/8:ℝ) hb hc]

set_option maxHeartbeats 0 in
private theorem cert141 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c141 (interpret a b c d) := by
  change (0 ≤ 169*c + 49*d + (-400)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (13/20:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert142 (a b c d : ℝ) (h : Silence a b c d) : RenewalResolution.c142 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (ContactTests a b c d) ∨ ¬(0 ≤ (-527)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ (-223)*a + 5*b + 5*c + 5*d)
  rcases h with v | v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))))

set_option maxHeartbeats 0 in
private theorem cert143 (a b c d : ℝ) (h : Pinned a b c d) : RenewalResolution.c143 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (MediumTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ (ContactTests a b c d) ∨ ¬(0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ (PeakTests a b c d)
  rcases h with v | v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl v))))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr v)))))))

set_option maxHeartbeats 0 in
private theorem cert146 (a b c d : ℝ) : RenewalResolution.c146 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ (-1135)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 243*a + (-973)*b + 243*c + 243*d) ∨ ¬(0 ≤ 405*a + 405*b + (-811)*c + 405*d) ∨ ¬(0 ≤ 567*a + 567*b + 567*c + (-649)*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert148 (a b c d : ℝ) (h : Midpoint a b c d) : RenewalResolution.c148 (interpret a b c d) := by
  change ¬(0 ≤ (-289)*a + 243*b + 243*c + (-213)*d) ∨ ¬(0 ≤ 81*a + 43*b + 43*c + (-71)*d) ∨ ¬(0 ≤ 15*a + 15*b + 15*c + (-23)*d)
  rcases h with v | v | v
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr (by linarith only [v])))

set_option maxHeartbeats 0 in
private theorem cert149 (a b c d : ℝ) : RenewalResolution.c149 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ 243*a + 243*b + 243*c + (-251)*d) ∨ ¬(0 ≤ (-907)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + 81*b + (-166)*c + 81*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
    · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert150 (a b c d : ℝ) : RenewalResolution.c150 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ (-1429)*a + 243*b + 243*c + 243*d) ∨ ¬(0 ≤ 405*a + (-1267)*b + 405*c + 405*d) ∨ ¬(0 ≤ 243*a + 243*b + (-593)*c + 243*d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-128)*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert153 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c153 (interpret a b c d) := by
  change (0 ≤ 1369*a + 144*d + (-2401)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (37/49:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert155 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c155 (interpret a b c d) := by
  change (0 ≤ 225*c + 49*d + (-484)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (15/22:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert157 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c157 (interpret a b c d) := by
  change (0 ≤ 289*b + 36*d + (-529)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (17/23:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert158 (a b c d : ℝ) : RenewalResolution.c158 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ (-565)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + (-242)*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + 81*b + (-242)*c + 81*d) ∨ ¬(0 ≤ 567*a + 567*b + 567*c + (-725)*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert159 (a b c d : ℝ) : RenewalResolution.c159 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ 15*a + 15*b + 15*c + (-23)*d) ∨ ¬(0 ≤ (-16)*a + 3*b + 3*c + 3*d) ∨ ¬(0 ≤ 9*a + (-29)*b + 9*c + 9*d) ∨ ¬(0 ≤ 21*a + 21*b + (-55)*c + 21*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
    · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert160 (a b c d : ℝ) : RenewalResolution.c160 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 567*a + (-1637)*b + 567*c + 567*d) ∨ ¬(0 ≤ 567*a + 567*b + (-1637)*c + 567*d) ∨ ¬(0 ≤ 243*a + 243*b + 243*c + (-308)*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert161 (a b c d : ℝ) : RenewalResolution.c161 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ ¬(0 ≤ (-1135)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + (-223)*b + 81*c + 81*d) ∨ ¬(0 ≤ 1053*a + 1053*b + 1053*c + (-1379)*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert163 (a b c d : ℝ) : RenewalResolution.c163 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ (-869)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + (-394)*b + 81*c + 81*d) ∨ ¬(0 ≤ 567*a + 567*b + (-1333)*c + 567*d) ∨ ¬(0 ≤ 243*a + 243*b + 243*c + (-232)*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert164 (a b c d : ℝ) : RenewalResolution.c164 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ (-35)*a + 3*b + 3*c + 3*d) ∨ ¬(0 ≤ 3*a + (-16)*b + 3*c + 3*d) ∨ ¬(0 ≤ 6*a + 6*b + (-13)*c + 6*d) ∨ ¬(0 ≤ 39*a + 39*b + 39*c + (-37)*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert166 (a b c d : ℝ) : RenewalResolution.c166 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ (-1211)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 243*a + (-1049)*b + 243*c + 243*d) ∨ ¬(0 ≤ 405*a + 405*b + (-887)*c + 405*d) ∨ ¬(0 ≤ 162*a + 162*b + 162*c + (-161)*d)
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert167 (a b c d : ℝ) : RenewalResolution.c167 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(PeakTests a b c d)
  classical
  by_cases pass : PeakTests a b c d
  · rcases pass.1 with v | v
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inl (by linarith only [v])))
  · exact (Or.inr (Or.inr pass))

set_option maxHeartbeats 0 in
private theorem cert168 (a b c d : ℝ) : RenewalResolution.c168 (interpret a b c d) := by
  change ¬(PeakTests a b c d) ∨ ¬(0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 567*a + (-1637)*b + 567*c + 567*d) ∨ ¬(0 ≤ 567*a + 567*b + (-1637)*c + 567*d) ∨ ¬(0 ≤ 243*a + 243*b + 243*c + (-308)*d)
  classical
  by_cases pass : PeakTests a b c d
  · rcases pass.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert169 (a b c d : ℝ) : RenewalResolution.c169 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ ¬(PeakTests a b c d) ∨ ¬(0 ≤ (-1135)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 81*a + (-223)*b + 81*c + 81*d) ∨ ¬(0 ≤ 1053*a + 1053*b + 1053*c + (-1379)*d)
  classical
  by_cases pass : PeakTests a b c d
  · rcases pass.2.2.2 with v | v | v | v
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inr (Or.inl pass))

set_option maxHeartbeats 0 in
private theorem cert170 (a b c d : ℝ) : RenewalResolution.c170 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 5*b + 5*c + 5*d) ∨ ¬(ContactTests a b c d) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 5*d + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 81*d + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ (-4)*a + 3*b) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 5*d + (-304)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 243*a + 243*b + 243*c + 15*d + (-1292)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 243*a + 243*b + 243*c + 243*d + (-1292)*(atlasHarmonic b d) + (-456)*(atlasHarmonic c d))
  classical
  by_cases pass : ContactTests a b c d
  · rcases pass.2.2.2.1 with v | v | v | v | v | v | v
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))))
  · exact (Or.inr (Or.inl pass))

set_option maxHeartbeats 0 in
private theorem cert171 (a b c d : ℝ) (h : HarmonicTeam a b c d) : RenewalResolution.c171 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 81*a + 81*b + (-71)*c + 81*d + (-304)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 27*a + 27*b + (-49)*c + 27*d) ∨ ¬(0 ≤ 81*a + 81*b + 5*c + 5*d + (-152)*(atlasHarmonic b c))
  rcases h with v | v | v | v | v | v | v | v | v
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))))
  · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
  · exact (Or.inl (by linarith only [v]))
  · exact (Or.inr (Or.inl (by linarith only [v])))

set_option maxHeartbeats 0 in
private theorem cert173 (a b c d : ℝ) : RenewalResolution.c173 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4332)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 2025*c + (-1243)*d + (-4332)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4332)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 2025*c + 657*d + (-7600)*(atlasHarmonic a d) + (-4332)*(atlasHarmonic b d))
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert174 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c174 (interpret a b c d) := by
  change (0 ≤ 100*a + 49*c + (-289)*(atlasHarmonic a c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a c (10/17:ℝ) ha hc]

set_option maxHeartbeats 0 in
private theorem cert175 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c175 (interpret a b c d) := by
  change (0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b c (10/17:ℝ) hb hc]

set_option maxHeartbeats 0 in
private theorem cert177 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c177 (interpret a b c d) := by
  change (0 ≤ 729*b + 16*d + (-961)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (27/31:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert178 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c178 (interpret a b c d) := by
  change (0 ≤ 196*c + 9*d + (-289)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (14/17:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert180 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c180 (interpret a b c d) := by
  change (0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (9/11:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert181 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c181 (interpret a b c d) := by
  change (0 ≤ 361*b + 100*d + (-841)*(atlasHarmonic b d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b d (19/29:ℝ) hb hd]

set_option maxHeartbeats 0 in
private theorem cert182 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c182 (interpret a b c d) := by
  change (0 ≤ 361*c + 100*d + (-841)*(atlasHarmonic c d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent c d (19/29:ℝ) hc hd]

set_option maxHeartbeats 0 in
private theorem cert183 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c183 (interpret a b c d) := by
  change (0 ≤ 361*a + 64*d + (-729)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (19/27:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert184 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c184 (interpret a b c d) := by
  change (0 ≤ 144*b + 121*c + (-529)*(atlasHarmonic b c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b c (12/23:ℝ) hb hc]

set_option maxHeartbeats 0 in
private theorem cert187 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c187 (interpret a b c d) := by
  change (0 ≤ 169*a + 121*b + (-576)*(atlasHarmonic a b))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a b (13/24:ℝ) ha hb]

set_option maxHeartbeats 0 in
private theorem cert189 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c189 (interpret a b c d) := by
  change (0 ≤ 144*a + 25*d + (-289)*(atlasHarmonic a d))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent a d (12/17:ℝ) ha hd]

set_option maxHeartbeats 0 in
private theorem cert190 (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) : RenewalResolution.c190 (interpret a b c d) := by
  change (0 ≤ 625*b + 529*c + (-2304)*(atlasHarmonic b c))
  have hb : 0 ≤ b := ha.trans hab
  have hc : 0 ≤ c := hb.trans hbc
  have hd : 0 ≤ d := hc.trans hcd
  linarith only [atlas_harmonic_tangent b c (25/48:ℝ) hb hc]

set_option maxHeartbeats 0 in
private theorem cert193 (a b c d : ℝ) : RenewalResolution.c193 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ (-329)*a + 27*b + 27*c + 27*d) ∨ ¬(0 ≤ 3321*a + (-10207)*b + 3321*c + 3321*d) ∨ ¬(0 ≤ 3321*a + 3321*b + (-10207)*c + 3321*d) ∨ ¬(0 ≤ 11961*a + 11961*b + 11961*c + (-15095)*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert194 (a b c d : ℝ) : RenewalResolution.c194 (interpret a b c d) := by
  change ¬(MediumTests a b c d) ∨ ¬(0 ≤ (-24383)*a + 2673*b + 2673*c + 2673*d) ∨ ¬(0 ≤ 6291*a + (-20765)*b + 6291*c + 6291*d) ∨ ¬(0 ≤ 6291*a + 6291*b + (-20765)*c + 6291*d) ∨ ¬(0 ≤ 11907*a + 11907*b + 11907*c + (-15149)*d)
  classical
  by_cases pass : MediumTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert195 (a b c d : ℝ) : RenewalResolution.c195 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 2025*c + (-996)*d + (-4579)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4579)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 2025*c + 904*d + (-7600)*(atlasHarmonic a d) + (-4579)*(atlasHarmonic b d))
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with v | v | v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert196 (a b c d : ℝ) : RenewalResolution.c196 (interpret a b c d) := by
  change ¬(CrossTests a b c d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4522)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 2025*c + (-1053)*d + (-4522)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4522)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 2025*a + 2025*b + 2025*c + 847*d + (-7600)*(atlasHarmonic a d) + (-4522)*(atlasHarmonic b d))
  classical
  by_cases pass : CrossTests a b c d
  · rcases pass.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with v | v | v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert197 (a b c d : ℝ) : RenewalResolution.c197 (interpret a b c d) := by
  change ¬(PeakTests a b c d) ∨ ¬(0 ≤ (-329)*a + 27*b + 27*c + 27*d) ∨ ¬(0 ≤ 3321*a + (-10207)*b + 3321*c + 3321*d) ∨ ¬(0 ≤ 3321*a + 3321*b + (-10207)*c + 3321*d) ∨ ¬(0 ≤ 11961*a + 11961*b + 11961*c + (-15095)*d)
  classical
  by_cases pass : PeakTests a b c d
  · rcases pass.2.2.1 with v | v | v | v
    · exact (Or.inr (Or.inl (by linarith only [v])))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v])))))
  · exact (Or.inl pass)

set_option maxHeartbeats 0 in
private theorem cert198 (a b c d : ℝ) : RenewalResolution.c198 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 5*b + 5*c + 5*d) ∨ ¬(ContactTests a b c d) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 5*d + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 81*d + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 5*b + 81*c + 5*d + (-304)*(atlasHarmonic b c)) ∨ ¬(0 ≤ (-7)*a + 5*b) ∨ ¬(0 ≤ 405*a + 405*b + 405*c + 25*d + (-2128)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 405*a + 405*b + 405*c + 405*d + (-2128)*(atlasHarmonic b d) + (-760)*(atlasHarmonic c d))
  classical
  by_cases pass : ContactTests a b c d
  · rcases pass.2.2.2.2 with v | v | v | v | v | v | v
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))))
    · exact (Or.inl (by linarith only [v]))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v]))))))))
    · exact (Or.inr (Or.inr (Or.inl (by linarith only [v]))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by linarith only [v])))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith only [v]))))))))
  · exact (Or.inr (Or.inl pass))

set_option maxHeartbeats 0 in
private theorem cert199 (a b c d : ℝ) : RenewalResolution.c199 (interpret a b c d) := by
  change ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3⟩ := h
  linarith only [v0,v1,v2,v3]

set_option maxHeartbeats 0 in
private theorem cert200 (a b c d : ℝ) : RenewalResolution.c200 (interpret a b c d) := by
  change ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 961*b + 81*d + (-1600)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 5*b + (-71)*c + 5*d) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 100*a + 49*c + (-289)*(atlasHarmonic a c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert207 (a b c d : ℝ) : RenewalResolution.c207 (interpret a b c d) := by
  change ¬(0 ≤ 16*b + 1*d + (-25)*(atlasHarmonic b d)) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 6*a + 6*b + (-13)*c + 6*d) ∨ (0 ≤ 162*a + 162*b + 162*c + (-161)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert208 (a b c d : ℝ) : RenewalResolution.c208 (interpret a b c d) := by
  change ¬(0 ≤ 16*b + 1*d + (-25)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 81*a + 81*b + (-185)*c + 81*d) ∨ (0 ≤ 39*a + 39*b + 39*c + (-37)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert209 (a b c d : ℝ) : RenewalResolution.c209 (interpret a b c d) := by
  change ¬(0 ≤ 16*b + 1*d + (-25)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 81*a + 81*b + (-185)*c + 81*d) ∨ (0 ≤ 39*a + 39*b + 39*c + (-37)*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-996)*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert211 (a b c d : ℝ) : RenewalResolution.c211 (interpret a b c d) := by
  change ¬(0 ≤ 361*b + 25*d + (-576)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 25*b + 9*c + (-64)*(atlasHarmonic b c)) ∨ (0 ≤ (-4)*a + 3*b)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert213 (a b c d : ℝ) : RenewalResolution.c213 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert214 (a b c d : ℝ) : RenewalResolution.c214 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 9*a + (-2)*d) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert216 (a b c d : ℝ) : RenewalResolution.c216 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-456)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert217 (a b c d : ℝ) : RenewalResolution.c217 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 5*b + 81*c + 81*d + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert218 (a b c d : ℝ) : RenewalResolution.c218 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ (0 ≤ 81*a + 5*b + 81*c + 5*d + (-304)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert219 (a b c d : ℝ) : RenewalResolution.c219 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ (0 ≤ 243*a + 243*b + 243*c + 15*d + (-1292)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert220 (a b c d : ℝ) : RenewalResolution.c220 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ (0 ≤ 243*a + 243*b + 243*c + 243*d + (-1292)*(atlasHarmonic b d) + (-456)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert221 (a b c d : ℝ) : RenewalResolution.c221 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ (-983)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 162*a + 162*b + 162*c + (-161)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert222 (a b c d : ℝ) : RenewalResolution.c222 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 81*a + 81*b + (-185)*c + 81*d) ∨ (0 ≤ 162*a + 162*b + 162*c + (-161)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert223 (a b c d : ℝ) : RenewalResolution.c223 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 243*a + 243*b + 243*c + (-251)*d) ∨ (0 ≤ 405*a + 405*b + (-887)*c + 405*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert225 (a b c d : ℝ) : RenewalResolution.c225 (interpret a b c d) := by
  change ¬(0 ≤ 1156*b + 169*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*c + 256*d + (-1849)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ (-907)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert226 (a b c d : ℝ) : RenewalResolution.c226 (interpret a b c d) := by
  change ¬(0 ≤ 1156*b + 169*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-456)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert227 (a b c d : ℝ) : RenewalResolution.c227 (interpret a b c d) := by
  change ¬(0 ≤ 1156*b + 169*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + (-52)*b + 5*c + 5*d) ∨ (0 ≤ (-232)*a + 15*b + 15*c + 15*d) ∨ (0 ≤ 405*a + 405*b + (-811)*c + 405*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert230 (a b c d : ℝ) : RenewalResolution.c230 (interpret a b c d) := by
  change ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 841*c + 289*d + (-2116)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-1135)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 567*a + (-1637)*b + 567*c + 567*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert233 (a b c d : ℝ) : RenewalResolution.c233 (interpret a b c d) := by
  change ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 729*a + 729*b + 729*c + (-1171)*d) ∨ ¬(0 ≤ 729*a + 169*d + (-1600)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert235 (a b c d : ℝ) : RenewalResolution.c235 (interpret a b c d) := by
  change ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ (-223)*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 144*a + 25*d + (-289)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert236 (a b c d : ℝ) : RenewalResolution.c236 (interpret a b c d) := by
  change ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 144*a + 25*d + (-289)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert237 (a b c d : ℝ) : RenewalResolution.c237 (interpret a b c d) := by
  change ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ (-394)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 729*a + 169*d + (-1600)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert238 (a b c d : ℝ) : RenewalResolution.c238 (interpret a b c d) := by
  change ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + (-1171)*d) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1429)*a + 243*b + 243*c + 243*d) ∨ (0 ≤ 9*a + (-29)*b + 9*c + 9*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert239 (a b c d : ℝ) : RenewalResolution.c239 (interpret a b c d) := by
  change ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + (-1171)*d) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 405*a + (-1267)*b + 405*c + 405*d) ∨ (0 ≤ 9*a + (-29)*b + 9*c + 9*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert240 (a b c d : ℝ) : RenewalResolution.c240 (interpret a b c d) := by
  change ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + (-1171)*d) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 243*a + 243*b + (-593)*c + 243*d) ∨ (0 ≤ 9*a + (-29)*b + 9*c + 9*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert241 (a b c d : ℝ) : RenewalResolution.c241 (interpret a b c d) := by
  change ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + (-1171)*d) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 81*a + 81*b + 81*c + (-128)*d) ∨ (0 ≤ 9*a + (-29)*b + 9*c + 9*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert242 (a b c d : ℝ) : RenewalResolution.c242 (interpret a b c d) := by
  change ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ (-394)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert243 (a b c d : ℝ) : RenewalResolution.c243 (interpret a b c d) := by
  change ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 567*a + 567*b + 567*c + 187*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ (0 ≤ 9*a + (-29)*b + 9*c + 9*d) ∨ ¬(0 ≤ 361*a + 64*d + (-729)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert245 (a b c d : ℝ) : RenewalResolution.c245 (interpret a b c d) := by
  change ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 567*a + 567*b + 35*c + 567*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ (-289)*a + 243*b + 243*c + (-213)*d) ∨ (0 ≤ (-16)*a + 3*b + 3*c + 3*d) ∨ ¬(0 ≤ 361*a + 64*d + (-729)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert246 (a b c d : ℝ) : RenewalResolution.c246 (interpret a b c d) := by
  change ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 567*a + 567*b + 35*c + 567*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ (-289)*a + 243*b + 243*c + (-213)*d) ∨ (0 ≤ 21*a + 21*b + (-55)*c + 21*d) ∨ ¬(0 ≤ 361*a + 64*d + (-729)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert247 (a b c d : ℝ) : RenewalResolution.c247 (interpret a b c d) := by
  change ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert248 (a b c d : ℝ) : RenewalResolution.c248 (interpret a b c d) := by
  change ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-939)*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert249 (a b c d : ℝ) : RenewalResolution.c249 (interpret a b c d) := by
  change ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 169*d + (-1600)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert250 (a b c d : ℝ) : RenewalResolution.c250 (interpret a b c d) := by
  change ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4636)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 169*d + (-1600)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert253 (a b c d : ℝ) : RenewalResolution.c253 (interpret a b c d) := by
  change ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 5*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 5*c + 5*d + (-152)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 100*a + 49*c + (-289)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert255 (a b c d : ℝ) : RenewalResolution.c255 (interpret a b c d) := by
  change ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 405*a + 405*b + (-887)*c + 405*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-996)*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert256 (a b c d : ℝ) : RenewalResolution.c256 (interpret a b c d) := by
  change ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ (-983)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert257 (a b c d : ℝ) : RenewalResolution.c257 (interpret a b c d) := by
  change ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ (-35)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert258 (a b c d : ℝ) : RenewalResolution.c258 (interpret a b c d) := by
  change ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 405*a + 405*b + (-811)*c + 405*d) ∨ ¬(0 ≤ 567*a + 567*b + 567*c + (-649)*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1243)*d + (-4332)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert259 (a b c d : ℝ) : RenewalResolution.c259 (interpret a b c d) := by
  change ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ (-232)*a + 15*b + 15*c + 15*d) ∨ (0 ≤ 81*a + 81*b + (-166)*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert260 (a b c d : ℝ) : RenewalResolution.c260 (interpret a b c d) := by
  change ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ 648*a + (-435)*b + 40*c + 40*d) ∨ (0 ≤ 567*a + 567*b + (-1333)*c + 567*d) ∨ (0 ≤ (-1211)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1053)*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert261 (a b c d : ℝ) : RenewalResolution.c261 (interpret a b c d) := by
  change ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 6*a + 6*b + (-13)*c + 6*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4332)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert262 (a b c d : ℝ) : RenewalResolution.c262 (interpret a b c d) := by
  change ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + (-52)*b + 5*c + 5*d) ∨ (0 ≤ (-232)*a + 15*b + 15*c + 15*d) ∨ (0 ≤ 81*a + 81*b + (-166)*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert263 (a b c d : ℝ) : RenewalResolution.c263 (interpret a b c d) := by
  change ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 5*d + (-304)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 9*a + 1*c + (-16)*(atlasHarmonic a c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert264 (a b c d : ℝ) : RenewalResolution.c264 (interpret a b c d) := by
  change ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert266 (a b c d : ℝ) : RenewalResolution.c266 (interpret a b c d) := by
  change ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 5*b + 81*c + 5*d + (-304)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2⟩ := h
  linarith only [v0,v1,v2]

set_option maxHeartbeats 0 in
private theorem cert267 (a b c d : ℝ) : RenewalResolution.c267 (interpret a b c d) := by
  change ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 5*b + 81*c + 81*d + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert268 (a b c d : ℝ) : RenewalResolution.c268 (interpret a b c d) := by
  change ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 225*b + 196*c + (-841)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 961*a + 81*d + (-1600)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1369*a + 144*d + (-2401)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert269 (a b c d : ℝ) : RenewalResolution.c269 (interpret a b c d) := by
  change ¬(0 ≤ 729*a + 4*d + (-841)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 729*a + 729*b + 729*c + (-487)*d + (-1520)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert271 (a b c d : ℝ) : RenewalResolution.c271 (interpret a b c d) := by
  change ¬(0 ≤ 729*a + 4*d + (-841)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (0 ≤ 729*a + 729*b + 729*c + (-373)*d + (-1634)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert273 (a b c d : ℝ) : RenewalResolution.c273 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 16*b + 1*d + (-25)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert274 (a b c d : ℝ) : RenewalResolution.c274 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 25*d + (-576)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-251)*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-996)*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert276 (a b c d : ℝ) : RenewalResolution.c276 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-251)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert277 (a b c d : ℝ) : RenewalResolution.c277 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 900*b + 121*d + (-1681)*(atlasHarmonic b d)) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ ¬(0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1053)*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert278 (a b c d : ℝ) : RenewalResolution.c278 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 81*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + (-973)*b + 243*c + 243*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert280 (a b c d : ℝ) : RenewalResolution.c280 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-996)*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert281 (a b c d : ℝ) : RenewalResolution.c281 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 36*c + 25*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + (-33)*b + 5*c + 5*d) ∨ (0 ≤ (-417)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert283 (a b c d : ℝ) : RenewalResolution.c283 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + (-1049)*b + 243*c + 243*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert284 (a b c d : ℝ) : RenewalResolution.c284 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 162*a + (-85)*b + 10*c + 10*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-649)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert285 (a b c d : ℝ) : RenewalResolution.c285 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-649)*d) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert286 (a b c d : ℝ) : RenewalResolution.c286 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + (-52)*b + 5*c + 5*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-251)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert287 (a b c d : ℝ) : RenewalResolution.c287 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + (-451)*b + 81*c + 81*d) ∨ (0 ≤ 162*a + 162*b + 162*c + (-161)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert288 (a b c d : ℝ) : RenewalResolution.c288 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ ¬(0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 162*a + (-85)*b + 10*c + 10*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-251)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert289 (a b c d : ℝ) : RenewalResolution.c289 (interpret a b c d) := by
  change ¬(0 ≤ 7629847801*a + 119224561*d + (-9656599824)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-939)*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert291 (a b c d : ℝ) : RenewalResolution.c291 (interpret a b c d) := by
  change ¬(0 ≤ 2209*a + 36*d + (-2809)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1089*b + 196*d + (-2209)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ (-1135)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert292 (a b c d : ℝ) : RenewalResolution.c292 (interpret a b c d) := by
  change ¬(0 ≤ 2209*a + 36*d + (-2809)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ ¬(0 ≤ 529*c + 289*d + (-1600)*(atlasHarmonic c d)) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + (-156)*b + 15*c + 34*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4332)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert293 (a b c d : ℝ) : RenewalResolution.c293 (interpret a b c d) := by
  change ¬(0 ≤ 2209*a + 36*d + (-2809)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ ¬(0 ≤ 529*c + 289*d + (-1600)*(atlasHarmonic c d)) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + (-156)*b + 15*c + 34*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1243)*d + (-4332)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert294 (a b c d : ℝ) : RenewalResolution.c294 (interpret a b c d) := by
  change ¬(0 ≤ 2209*a + 36*d + (-2809)*(atlasHarmonic a d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-251)*d) ∨ (0 ≤ 81*a + (-451)*b + 81*c + 81*d) ∨ (0 ≤ (-1211)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert295 (a b c d : ℝ) : RenewalResolution.c295 (interpret a b c d) := by
  change ¬(0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 324*b + 121*d + (-841)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + (-223)*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert296 (a b c d : ℝ) : RenewalResolution.c296 (interpret a b c d) := by
  change ¬(0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 243*a + (-156)*b + 15*c + 34*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert297 (a b c d : ℝ) : RenewalResolution.c297 (interpret a b c d) := by
  change ¬(0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 289*b + 36*d + (-529)*(atlasHarmonic b d)) ∨ (0 ≤ (-1211)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert298 (a b c d : ℝ) : RenewalResolution.c298 (interpret a b c d) := by
  change ¬(0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ (-232)*a + 15*b + 15*c + 15*d) ∨ (0 ≤ 567*a + 567*b + 567*c + (-649)*d) ∨ (0 ≤ 243*a + (-1049)*b + 243*c + 243*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert299 (a b c d : ℝ) : RenewalResolution.c299 (interpret a b c d) := by
  change ¬(0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 648*a + 648*b + 648*c + (-701)*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ (0 ≤ (-1211)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert303 (a b c d : ℝ) : RenewalResolution.c303 (interpret a b c d) := by
  change ¬(0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d)) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ 648*a + (-435)*b + 40*c + 40*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + (-394)*b + 81*c + 81*d) ∨ (0 ≤ (-1211)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert304 (a b c d : ℝ) : RenewalResolution.c304 (interpret a b c d) := by
  change ¬(0 ≤ 1369*a + 25*d + (-1764)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1089*b + 196*d + (-2209)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ (-1211)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert305 (a b c d : ℝ) : RenewalResolution.c305 (interpret a b c d) := by
  change ¬(0 ≤ 1369*a + 25*d + (-1764)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert306 (a b c d : ℝ) : RenewalResolution.c306 (interpret a b c d) := by
  change ¬(0 ≤ 1369*a + 25*d + (-1764)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*a + (-1)*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-649)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert307 (a b c d : ℝ) : RenewalResolution.c307 (interpret a b c d) := by
  change ¬(0 ≤ 1369*a + 25*d + (-1764)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 35*a + (-8)*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-649)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert308 (a b c d : ℝ) : RenewalResolution.c308 (interpret a b c d) := by
  change ¬(0 ≤ 1369*a + 25*d + (-1764)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ (-71)*a + 5*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-649)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert309 (a b c d : ℝ) : RenewalResolution.c309 (interpret a b c d) := by
  change ¬(0 ≤ 1369*a + 25*d + (-1764)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-649)*d) ∨ ¬(0 ≤ 6*a + 6*b + (-13)*c + 6*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert310 (a b c d : ℝ) : RenewalResolution.c310 (interpret a b c d) := by
  change ¬(0 ≤ 484*a + 9*d + (-625)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 900*b + 121*d + (-1681)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-71)*a + 5*b + 5*c + 5*d) ∨ ¬(0 ≤ 648*a + (-435)*b + 40*c + 40*d) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert312 (a b c d : ℝ) : RenewalResolution.c312 (interpret a b c d) := by
  change ¬(0 ≤ 4096*a + 81*d + (-5329)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 961*b + 196*d + (-2025)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ (0 ≤ (-232)*a + 15*b + 15*c + 15*d) ∨ (0 ≤ 243*a + (-973)*b + 243*c + 243*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert314 (a b c d : ℝ) : RenewalResolution.c314 (interpret a b c d) := by
  change ¬(0 ≤ 3025*a + 64*d + (-3969)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 900*b + 121*d + (-1681)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ (-1135)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert316 (a b c d : ℝ) : RenewalResolution.c316 (interpret a b c d) := by
  change ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 81*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ (0 ≤ (-289)*a + 243*b + 243*c + (-213)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert317 (a b c d : ℝ) : RenewalResolution.c317 (interpret a b c d) := by
  change ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 567*a + 567*b + (-1637)*c + 567*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert319 (a b c d : ℝ) : RenewalResolution.c319 (interpret a b c d) := by
  change ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 841*c + 289*d + (-2116)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-1135)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 567*a + 567*b + (-1637)*c + 567*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert323 (a b c d : ℝ) : RenewalResolution.c323 (interpret a b c d) := by
  change ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-456)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-4)*a + 3*b)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert324 (a b c d : ℝ) : RenewalResolution.c324 (interpret a b c d) := by
  change ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 841*c + 289*d + (-2116)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 567*a + 567*b + (-1637)*c + 567*d) ∨ (0 ≤ 1053*a + 1053*b + 1053*c + (-1379)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert325 (a b c d : ℝ) : RenewalResolution.c325 (interpret a b c d) := by
  change ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*c + (-9)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c)) ∨ (0 ≤ (-4)*a + 3*b)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert326 (a b c d : ℝ) : RenewalResolution.c326 (interpret a b c d) := by
  change ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ ¬(0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 243*a + 243*b + 243*c + (-308)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert327 (a b c d : ℝ) : RenewalResolution.c327 (interpret a b c d) := by
  change ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-329)*a + 27*b + 27*c + 27*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert328 (a b c d : ℝ) : RenewalResolution.c328 (interpret a b c d) := by
  change ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 3321*a + 3321*b + (-10207)*c + 3321*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert329 (a b c d : ℝ) : RenewalResolution.c329 (interpret a b c d) := by
  change ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 11961*a + 11961*b + 11961*c + (-15095)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert333 (a b c d : ℝ) : RenewalResolution.c333 (interpret a b c d) := by
  change ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 361*b + 81*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + 197*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert334 (a b c d : ℝ) : RenewalResolution.c334 (interpret a b c d) := by
  change ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 361*b + 81*d + (-784)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + 197*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert335 (a b c d : ℝ) : RenewalResolution.c335 (interpret a b c d) := by
  change ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 5*d + (-152)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert337 (a b c d : ℝ) : RenewalResolution.c337 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 9*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-242)*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert339 (a b c d : ℝ) : RenewalResolution.c339 (interpret a b c d) := by
  change ¬(0 ≤ 441*a + 25*d + (-676)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 225*b + 196*c + (-841)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 361*b + 81*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ ¬(0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert341 (a b c d : ℝ) : RenewalResolution.c341 (interpret a b c d) := by
  change ¬(0 ≤ 361*a + 25*d + (-576)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ (0 ≤ 567*a + 567*b + 567*c + 187*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ (-289)*a + 243*b + 243*c + (-213)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert342 (a b c d : ℝ) : RenewalResolution.c342 (interpret a b c d) := by
  change ¬(0 ≤ 196*a + 25*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 324*b + 121*d + (-841)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 9*a + (-29)*b + 9*c + 9*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert343 (a b c d : ℝ) : RenewalResolution.c343 (interpret a b c d) := by
  change ¬(0 ≤ 196*a + 25*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert347 (a b c d : ℝ) : RenewalResolution.c347 (interpret a b c d) := by
  change ¬(0 ≤ 289*a + 49*d + (-576)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ ¬(0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 729*a + 729*b + 729*c + 197*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert353 (a b c d : ℝ) : RenewalResolution.c353 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ (-223)*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert354 (a b c d : ℝ) : RenewalResolution.c354 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ ¬(0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert355 (a b c d : ℝ) : RenewalResolution.c355 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ ¬(0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert356 (a b c d : ℝ) : RenewalResolution.c356 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 35*c + 567*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert357 (a b c d : ℝ) : RenewalResolution.c357 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + 187*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert358 (a b c d : ℝ) : RenewalResolution.c358 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 35*c + 567*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ (0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert359 (a b c d : ℝ) : RenewalResolution.c359 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + 187*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ (0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert361 (a b c d : ℝ) : RenewalResolution.c361 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 567*a + 567*b + 35*c + 567*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ (0 ≤ 9*a + (-29)*b + 9*c + 9*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert362 (a b c d : ℝ) : RenewalResolution.c362 (interpret a b c d) := by
  change ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 567*a + 567*b + 35*c + 567*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ (0 ≤ 21*a + 21*b + (-55)*c + 21*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert363 (a b c d : ℝ) : RenewalResolution.c363 (interpret a b c d) := by
  change ¬(0 ≤ 1*a + (-1)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1681*b + 25*d + (-2116)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 5*c + (-14)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert364 (a b c d : ℝ) : RenewalResolution.c364 (interpret a b c d) := by
  change ¬(0 ≤ 1*a + (-1)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 225*c + 49*d + (-484)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert365 (a b c d : ℝ) : RenewalResolution.c365 (interpret a b c d) := by
  change ¬(0 ≤ 1*a + (-1)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 4*d + (-841)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 25*c + 1*d + (-36)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert366 (a b c d : ℝ) : RenewalResolution.c366 (interpret a b c d) := by
  change ¬(0 ≤ 121*a + 1*d + (-144)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 225*b + 4*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 405*a + 405*b + (-887)*c + 405*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1053)*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert367 (a b c d : ℝ) : RenewalResolution.c367 (interpret a b c d) := by
  change ¬(0 ≤ 121*a + 1*d + (-144)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 729*c + 256*d + (-1849)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ (0 ≤ 162*a + 162*b + 162*c + (-161)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert368 (a b c d : ℝ) : RenewalResolution.c368 (interpret a b c d) := by
  change ¬(0 ≤ 121*a + 1*d + (-144)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 36*c + 25*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + (-33)*b + 5*c + 5*d) ∨ (0 ≤ (-417)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert369 (a b c d : ℝ) : RenewalResolution.c369 (interpret a b c d) := by
  change ¬(0 ≤ 121*a + 1*d + (-144)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 4*d + (-841)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ (-223)*a + 5*b + 5*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert372 (a b c d : ℝ) : RenewalResolution.c372 (interpret a b c d) := by
  change ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 169*c + 49*d + (-400)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert375 (a b c d : ℝ) : RenewalResolution.c375 (interpret a b c d) := by
  change ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1*a + (-1)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 784*c + 361*d + (-2209)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert376 (a b c d : ℝ) : RenewalResolution.c376 (interpret a b c d) := by
  change ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert378 (a b c d : ℝ) : RenewalResolution.c378 (interpret a b c d) := by
  change ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 900*b + 121*d + (-1681)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 961*c + 225*d + (-2116)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c)) ∨ (0 ≤ 81*a + 5*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 100*a + 49*c + (-289)*(atlasHarmonic a c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]

set_option maxHeartbeats 0 in
private theorem cert379 (a b c d : ℝ) : RenewalResolution.c379 (interpret a b c d) := by
  change ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 49*b + 25*c + (-144)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 4*b + 1*c + (-9)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert382 (a b c d : ℝ) : RenewalResolution.c382 (interpret a b c d) := by
  change ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 196*a + 25*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 49*b + 25*c + (-144)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert383 (a b c d : ℝ) : RenewalResolution.c383 (interpret a b c d) := by
  change ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 169*a + 25*d + (-324)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert384 (a b c d : ℝ) : RenewalResolution.c384 (interpret a b c d) := by
  change ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 36*c + 25*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert387 (a b c d : ℝ) : RenewalResolution.c387 (interpret a b c d) := by
  change ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 36*c + 25*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-125)*a + 27*b + 27*c + 27*d) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert388 (a b c d : ℝ) : RenewalResolution.c388 (interpret a b c d) := by
  change ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert390 (a b c d : ℝ) : RenewalResolution.c390 (interpret a b c d) := by
  change ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-125)*a + 27*b + 27*c + 27*d) ∨ ¬(0 ≤ 729*a + 729*b + 45*c + 729*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + 197*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert392 (a b c d : ℝ) : RenewalResolution.c392 (interpret a b c d) := by
  change ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 529*b + 289*d + (-1600)*(atlasHarmonic b d)) ∨ (0 ≤ (-289)*a + 243*b + 243*c + (-213)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert393 (a b c d : ℝ) : RenewalResolution.c393 (interpret a b c d) := by
  change ¬(0 ≤ 64*a + 25*c + (-169)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 576*c + 49*d + (-961)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 16*c + 1*d + (-25)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert396 (a b c d : ℝ) : RenewalResolution.c396 (interpret a b c d) := by
  change ¬(0 ≤ 64*a + 25*c + (-169)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 361*a + 25*d + (-576)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1089*b + 196*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert397 (a b c d : ℝ) : RenewalResolution.c397 (interpret a b c d) := by
  change ¬(0 ≤ 64*a + 25*c + (-169)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert398 (a b c d : ℝ) : RenewalResolution.c398 (interpret a b c d) := by
  change ¬(0 ≤ 64*a + 25*b + (-169)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert399 (a b c d : ℝ) : RenewalResolution.c399 (interpret a b c d) := by
  change ¬(0 ≤ 64*a + 25*b + (-169)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 25*b + 9*c + (-64)*(atlasHarmonic b c)) ∨ (0 ≤ 81*a + 5*b + 81*c + 5*d + (-304)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]

set_option maxHeartbeats 0 in
private theorem cert401 (a b c d : ℝ) : RenewalResolution.c401 (interpret a b c d) := by
  change ¬(0 ≤ 64*a + 25*b + (-169)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 5*b + 81*c + 81*d + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert402 (a b c d : ℝ) : RenewalResolution.c402 (interpret a b c d) := by
  change ¬(0 ≤ 64*a + 25*b + (-169)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 243*a + 243*b + 243*c + 243*d + (-1292)*(atlasHarmonic b d) + (-456)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert403 (a b c d : ℝ) : RenewalResolution.c403 (interpret a b c d) := by
  change ¬(0 ≤ 64*a + 25*b + (-169)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*a + 25*d + (-576)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 441*a + 25*d + (-676)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert404 (a b c d : ℝ) : RenewalResolution.c404 (interpret a b c d) := by
  change ¬(0 ≤ 784*a + 361*b + (-2209)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 64*a + 25*b + (-169)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 4*b + 1*c + (-9)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert407 (a b c d : ℝ) : RenewalResolution.c407 (interpret a b c d) := by
  change ¬(0 ≤ 4*a + 1*b + (-9)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*c + (-144)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 7225*c + 1764*d + (-16129)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 243*a + 243*b + 243*c + 15*d + (-1292)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]

set_option maxHeartbeats 0 in
private theorem cert409 (a b c d : ℝ) : RenewalResolution.c409 (interpret a b c d) := by
  change ¬(0 ≤ 49*a + 25*b + (-144)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 1089*b + 196*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 961*a + 81*d + (-1600)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 225*c + 49*d + (-484)*(atlasHarmonic c d)) ∨ (0 ≤ 243*a + 243*b + 243*c + 243*d + (-1292)*(atlasHarmonic b d) + (-456)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 144*b + 121*c + (-529)*(atlasHarmonic b c)) ∨ (0 ≤ 405*a + 405*b + 405*c + 25*d + (-2128)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]

set_option maxHeartbeats 0 in
private theorem cert410 (a b c d : ℝ) : RenewalResolution.c410 (interpret a b c d) := by
  change ¬(0 ≤ 49*a + 25*b + (-144)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 225*b + 169*c + (-784)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 361*b + 81*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 225*c + 49*d + (-484)*(atlasHarmonic c d)) ∨ (0 ≤ 243*a + 243*b + 243*c + 243*d + (-1292)*(atlasHarmonic b d) + (-456)*(atlasHarmonic c d)) ∨ (0 ≤ (-7)*a + 5*b)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert412 (a b c d : ℝ) : RenewalResolution.c412 (interpret a b c d) := by
  change ¬(0 ≤ 49*a + 25*b + (-144)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 961*c + 225*d + (-2116)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 361*a + 64*d + (-729)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 169*a + 121*b + (-576)*(atlasHarmonic a b))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert414 (a b c d : ℝ) : RenewalResolution.c414 (interpret a b c d) := by
  change ¬(0 ≤ 1*a + 1*b + (-4)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 49*a + 25*b + (-144)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 49*b + 25*c + (-144)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 961*c + 225*d + (-2116)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c)) ∨ (0 ≤ (-4)*a + 3*b)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert416 (a b c d : ℝ) : RenewalResolution.c416 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 49*a + 25*d + (-144)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ ¬(0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert418 (a b c d : ℝ) : RenewalResolution.c418 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*c + 4*d + (-25)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 5*b + 81*c + 81*d + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert420 (a b c d : ℝ) : RenewalResolution.c420 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-125)*a + 27*b + 27*c + 27*d) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert421 (a b c d : ℝ) : RenewalResolution.c421 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ (-394)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert422 (a b c d : ℝ) : RenewalResolution.c422 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 3321*a + 3321*b + (-10207)*c + 3321*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert423 (a b c d : ℝ) : RenewalResolution.c423 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*c + 256*d + (-1849)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 567*a + (-1637)*b + 567*c + 567*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert424 (a b c d : ℝ) : RenewalResolution.c424 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-147)*b + 81*c + 81*d + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert430 (a b c d : ℝ) : RenewalResolution.c430 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-1135)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 567*a + (-1637)*b + 567*c + 567*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert431 (a b c d : ℝ) : RenewalResolution.c431 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-1135)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 567*a + 567*b + (-1637)*c + 567*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert435 (a b c d : ℝ) : RenewalResolution.c435 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-1021)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert436 (a b c d : ℝ) : RenewalResolution.c436 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*b + 25*d + (-121)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + (-33)*b + 5*c + 5*d) ∨ ¬(0 ≤ 39*a + (-8)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert437 (a b c d : ℝ) : RenewalResolution.c437 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 225*b + 4*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 81*a + (-71)*b + 5*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert439 (a b c d : ℝ) : RenewalResolution.c439 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 1521*a + 1*d + (-1600)*(atlasHarmonic a d)) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert440 (a b c d : ℝ) : RenewalResolution.c440 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 5*b + (-71)*c + 5*d) ∨ (0 ≤ 81*a + 81*b + (-71)*c + 81*d + (-304)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 100*a + 49*c + (-289)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert441 (a b c d : ℝ) : RenewalResolution.c441 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*c + 1*d + (-36)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 961*c + 225*d + (-2116)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 9*a + (-2)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert442 (a b c d : ℝ) : RenewalResolution.c442 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 50*a + (-11)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert447 (a b c d : ℝ) : RenewalResolution.c447 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ (0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 169*d + (-1600)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert448 (a b c d : ℝ) : RenewalResolution.c448 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-147)*a + (-52)*b + 5*c + 81*d) ∨ ¬(0 ≤ 289*b + 36*d + (-529)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert449 (a b c d : ℝ) : RenewalResolution.c449 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1369*a + 144*d + (-2401)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 625*b + 529*c + (-2304)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert450 (a b c d : ℝ) : RenewalResolution.c450 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 729*a + 4*d + (-841)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert451 (a b c d : ℝ) : RenewalResolution.c451 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 961*b + 196*d + (-2025)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-939)*d + (-4636)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert452 (a b c d : ℝ) : RenewalResolution.c452 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 289*a + 4*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 784*c + 361*d + (-2209)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 567*a + (-1637)*b + 567*c + 567*d) ∨ (0 ≤ 1053*a + 1053*b + 1053*c + (-1379)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert453 (a b c d : ℝ) : RenewalResolution.c453 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 7629847801*a + 119224561*d + (-9656599824)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 784*c + 361*d + (-2209)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert455 (a b c d : ℝ) : RenewalResolution.c455 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 7629847801*a + 119224561*d + (-9656599824)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + (-223)*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert456 (a b c d : ℝ) : RenewalResolution.c456 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 2209*a + 36*d + (-2809)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert457 (a b c d : ℝ) : RenewalResolution.c457 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 243*a + 243*b + 243*c + (-308)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert458 (a b c d : ℝ) : RenewalResolution.c458 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36481*a + 625*d + (-46656)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + (-223)*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert462 (a b c d : ℝ) : RenewalResolution.c462 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 3025*a + 64*d + (-3969)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 5*b + 81*c + 81*d + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert463 (a b c d : ℝ) : RenewalResolution.c463 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 3025*a + 64*d + (-3969)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert464 (a b c d : ℝ) : RenewalResolution.c464 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 3025*a + 64*d + (-3969)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*c + 9*d + (-64)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 729*b + 16*d + (-961)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert465 (a b c d : ℝ) : RenewalResolution.c465 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 841*c + 289*d + (-2116)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-147)*b + 81*c + 81*d + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert466 (a b c d : ℝ) : RenewalResolution.c466 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 841*c + 289*d + (-2116)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ (0 ≤ 3321*a + (-10207)*b + 3321*c + 3321*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert467 (a b c d : ℝ) : RenewalResolution.c467 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert469 (a b c d : ℝ) : RenewalResolution.c469 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 567*a + (-1637)*b + 567*c + 567*d) ∨ (0 ≤ 1053*a + 1053*b + 1053*c + (-1379)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert470 (a b c d : ℝ) : RenewalResolution.c470 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 324*a + 324*b + 324*c + (-189)*d + (-703)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert471 (a b c d : ℝ) : RenewalResolution.c471 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ 11961*a + 11961*b + 11961*c + (-15095)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert472 (a b c d : ℝ) : RenewalResolution.c472 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ ¬(0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 243*a + 243*b + 243*c + (-308)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert473 (a b c d : ℝ) : RenewalResolution.c473 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ (0 ≤ 3321*a + 3321*b + (-10207)*c + 3321*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert475 (a b c d : ℝ) : RenewalResolution.c475 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 3249*c + 961*d + (-7744)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-329)*a + 27*b + 27*c + 27*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert476 (a b c d : ℝ) : RenewalResolution.c476 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-565)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert477 (a b c d : ℝ) : RenewalResolution.c477 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ (-565)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert478 (a b c d : ℝ) : RenewalResolution.c478 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 243*a + 243*b + 243*c + (-308)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert479 (a b c d : ℝ) : RenewalResolution.c479 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1021)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-329)*a + 27*b + 27*c + 27*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert481 (a b c d : ℝ) : RenewalResolution.c481 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ (0 ≤ (-329)*a + 27*b + 27*c + 27*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert483 (a b c d : ℝ) : RenewalResolution.c483 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 256*a + 9*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert484 (a b c d : ℝ) : RenewalResolution.c484 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 256*a + 9*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert488 (a b c d : ℝ) : RenewalResolution.c488 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 361*a + 25*d + (-576)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ (0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 961*a + 81*d + (-1600)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert489 (a b c d : ℝ) : RenewalResolution.c489 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 361*a + 25*d + (-576)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert490 (a b c d : ℝ) : RenewalResolution.c490 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 196*a + 25*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 15*a + 15*b + 15*c + (-23)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert491 (a b c d : ℝ) : RenewalResolution.c491 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 196*a + 25*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + (-1171)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert492 (a b c d : ℝ) : RenewalResolution.c492 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert493 (a b c d : ℝ) : RenewalResolution.c493 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + (-1171)*d) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert494 (a b c d : ℝ) : RenewalResolution.c494 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + (-1171)*d) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-365)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert495 (a b c d : ℝ) : RenewalResolution.c495 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-365)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert496 (a b c d : ℝ) : RenewalResolution.c496 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 324*b + 121*d + (-841)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-365)*d) ∨ (0 ≤ (-565)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert497 (a b c d : ℝ) : RenewalResolution.c497 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 9*d + (-64)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert498 (a b c d : ℝ) : RenewalResolution.c498 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 567*a + 567*b + 567*c + 187*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ 21*a + 21*b + (-55)*c + 21*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert499 (a b c d : ℝ) : RenewalResolution.c499 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert500 (a b c d : ℝ) : RenewalResolution.c500 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*a + 25*d + (-576)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 841*c + 289*d + (-2116)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert501 (a b c d : ℝ) : RenewalResolution.c501 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-242)*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert502 (a b c d : ℝ) : RenewalResolution.c502 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 121*c + 81*d + (-400)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + 43*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert503 (a b c d : ℝ) : RenewalResolution.c503 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 121*c + 81*d + (-400)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 15*a + 15*b + 15*c + (-23)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert504 (a b c d : ℝ) : RenewalResolution.c504 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 121*c + 81*d + (-400)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d) ∨ (0 ≤ 81*a + (-147)*b + 81*c + 81*d + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert506 (a b c d : ℝ) : RenewalResolution.c506 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 64*a + 25*c + (-169)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert507 (a b c d : ℝ) : RenewalResolution.c507 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 81*a + 49*c + (-256)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 64*a + 25*c + (-169)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert508 (a b c d : ℝ) : RenewalResolution.c508 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert509 (a b c d : ℝ) : RenewalResolution.c509 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 7629847801*a + 119224561*d + (-9656599824)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 243*a + (-156)*b + 15*c + 34*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + 657*d + (-7600)*(atlasHarmonic a d) + (-4332)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert510 (a b c d : ℝ) : RenewalResolution.c510 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 49*a + 25*d + (-144)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1089*b + 196*d + (-2209)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert513 (a b c d : ℝ) : RenewalResolution.c513 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert514 (a b c d : ℝ) : RenewalResolution.c514 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*c + 9*d + (-64)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ 1369*a + 144*d + (-2401)*(atlasHarmonic a d)) ∨ (0 ≤ (-565)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert515 (a b c d : ℝ) : RenewalResolution.c515 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*c + 9*d + (-64)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-365)*d) ∨ ¬(0 ≤ 1369*a + 144*d + (-2401)*(atlasHarmonic a d)) ∨ (0 ≤ (-565)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert516 (a b c d : ℝ) : RenewalResolution.c516 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*c + 100*d + (-841)*(atlasHarmonic c d)) ∨ (0 ≤ (-24383)*a + 2673*b + 2673*c + 2673*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert517 (a b c d : ℝ) : RenewalResolution.c517 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*c + 100*d + (-841)*(atlasHarmonic c d)) ∨ (0 ≤ 6291*a + (-20765)*b + 6291*c + 6291*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert518 (a b c d : ℝ) : RenewalResolution.c518 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*c + 100*d + (-841)*(atlasHarmonic c d)) ∨ (0 ≤ 6291*a + 6291*b + (-20765)*c + 6291*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert519 (a b c d : ℝ) : RenewalResolution.c519 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + (-109)*b + 43*c + 43*d + (-76)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*c + 100*d + (-841)*(atlasHarmonic c d)) ∨ (0 ≤ 11907*a + 11907*b + 11907*c + (-15149)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert520 (a b c d : ℝ) : RenewalResolution.c520 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 100*d + (-841)*(atlasHarmonic b d)) ∨ (0 ≤ (-24383)*a + 2673*b + 2673*c + 2673*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert521 (a b c d : ℝ) : RenewalResolution.c521 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 100*d + (-841)*(atlasHarmonic b d)) ∨ (0 ≤ 6291*a + (-20765)*b + 6291*c + 6291*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert522 (a b c d : ℝ) : RenewalResolution.c522 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 100*d + (-841)*(atlasHarmonic b d)) ∨ (0 ≤ 6291*a + 6291*b + (-20765)*c + 6291*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert523 (a b c d : ℝ) : RenewalResolution.c523 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-725)*d) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 100*d + (-841)*(atlasHarmonic b d)) ∨ (0 ≤ 11907*a + 11907*b + 11907*c + (-15149)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert524 (a b c d : ℝ) : RenewalResolution.c524 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ 3321*a + (-10207)*b + 3321*c + 3321*d) ∨ ¬(0 ≤ 3321*a + 3321*b + (-10207)*c + 3321*d)
  by_contra! h
  obtain ⟨v0,v1,v2⟩ := h
  linarith only [v0,v1,v2]

set_option maxHeartbeats 0 in
private theorem cert525 (a b c d : ℝ) : RenewalResolution.c525 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 81*a + 5*b + (-71)*c + 5*d) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2⟩ := h
  linarith only [v0,v1,v2]

set_option maxHeartbeats 0 in
private theorem cert527 (a b c d : ℝ) : RenewalResolution.c527 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 121*c + 16*d + (-225)*(atlasHarmonic c d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 9*a + (-2)*d) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (0 ≤ 81*a + 5*b + 81*c + 5*d + (-152)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert528 (a b c d : ℝ) : RenewalResolution.c528 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 5*b + 81*c + 5*d + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert529 (a b c d : ℝ) : RenewalResolution.c529 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 49*b + 4*d + (-81)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + (-373)*d + (-1634)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 961*a + 81*d + (-1600)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert530 (a b c d : ℝ) : RenewalResolution.c530 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 25*b + 4*d + (-49)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 784*c + 361*d + (-2209)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 1521*a + 1*d + (-1600)*(atlasHarmonic a d)) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert531 (a b c d : ℝ) : RenewalResolution.c531 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert535 (a b c d : ℝ) : RenewalResolution.c535 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 5*c + 5*d + (-152)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 100*a + 49*c + (-289)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert537 (a b c d : ℝ) : RenewalResolution.c537 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ ¬(0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-996)*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert538 (a b c d : ℝ) : RenewalResolution.c538 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 324*a + 324*b + 20*c + 324*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert539 (a b c d : ℝ) : RenewalResolution.c539 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 729*a + 4*d + (-841)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-939)*d + (-4636)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert542 (a b c d : ℝ) : RenewalResolution.c542 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 7629847801*a + 119224561*d + (-9656599824)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert543 (a b c d : ℝ) : RenewalResolution.c543 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 7629847801*a + 119224561*d + (-9656599824)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1681*b + 25*d + (-2116)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 4*c + 1*d + (-9)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert544 (a b c d : ℝ) : RenewalResolution.c544 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 2209*a + 36*d + (-2809)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 567*a + 567*b + 567*c + (-649)*d) ∨ ¬(0 ≤ 2025*a + 2025*b + 2025*c + (-1243)*d + (-4332)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + 657*d + (-7600)*(atlasHarmonic a d) + (-4332)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert545 (a b c d : ℝ) : RenewalResolution.c545 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 4096*a + 81*d + (-5329)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 225*b + 4*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 289*c + 121*d + (-784)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 729*a + 729*b + 729*c + (-487)*d + (-1520)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert546 (a b c d : ℝ) : RenewalResolution.c546 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 4096*a + 81*d + (-5329)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 64*c + 25*d + (-169)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 324*a + 324*b + 324*c + (-189)*d + (-703)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert550 (a b c d : ℝ) : RenewalResolution.c550 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 16*d + (-961)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*c + 1*d + (-36)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 196*c + 9*d + (-289)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert551 (a b c d : ℝ) : RenewalResolution.c551 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 16*d + (-961)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*c + 1*d + (-36)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 100*a + 49*c + (-289)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 196*c + 9*d + (-289)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert552 (a b c d : ℝ) : RenewalResolution.c552 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 169*a + 4*d + (-225)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 729*a + 16*d + (-961)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*c + 1*d + (-36)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ ¬(0 ≤ 100*a + 49*c + (-289)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 729*b + 16*d + (-961)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 196*c + 9*d + (-289)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert553 (a b c d : ℝ) : RenewalResolution.c553 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ ¬(0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert556 (a b c d : ℝ) : RenewalResolution.c556 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 256*a + 9*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 25*c + 1*d + (-36)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + (-527)*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert557 (a b c d : ℝ) : RenewalResolution.c557 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 256*a + 9*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (0 ≤ 729*a + 729*b + 729*c + (-373)*d + (-1634)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert559 (a b c d : ℝ) : RenewalResolution.c559 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 441*a + 25*d + (-676)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*c + (-144)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 576*c + 49*d + (-961)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert560 (a b c d : ℝ) : RenewalResolution.c560 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 289*a + 49*d + (-576)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 169*a + 25*d + (-324)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 4*d + (-49)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + 904*d + (-7600)*(atlasHarmonic a d) + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert561 (a b c d : ℝ) : RenewalResolution.c561 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 1*a + (-1)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1156*b + 169*d + (-2209)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 9*c + 4*d + (-25)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert562 (a b c d : ℝ) : RenewalResolution.c562 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 1*a + (-1)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 5*b + 81*c + 5*d + (-152)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert564 (a b c d : ℝ) : RenewalResolution.c564 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*b + 1*d + (-36)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*c + 256*d + (-1849)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert567 (a b c d : ℝ) : RenewalResolution.c567 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*a + 1*d + (-144)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 25*d + (-576)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert568 (a b c d : ℝ) : RenewalResolution.c568 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 324*a + 324*b + 20*c + 20*d + (-703)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert569 (a b c d : ℝ) : RenewalResolution.c569 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 729*a + 729*b + 45*c + 45*d + (-1634)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert570 (a b c d : ℝ) : RenewalResolution.c570 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 567*a + 567*b + 35*c + 35*d + (-1216)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert571 (a b c d : ℝ) : RenewalResolution.c571 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 729*a + 729*b + 45*c + 45*d + (-1520)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 81*a + 4*d + (-121)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert573 (a b c d : ℝ) : RenewalResolution.c573 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 43*a + 81*b + (-109)*c + 43*d + (-76)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 144*a + 25*d + (-289)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert576 (a b c d : ℝ) : RenewalResolution.c576 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 5*d + (-304)*(atlasHarmonic a c)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 225*c + 49*d + (-484)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]

set_option maxHeartbeats 0 in
private theorem cert580 (a b c d : ℝ) : RenewalResolution.c580 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-71)*c + 5*d) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 225*c + 49*d + (-484)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert581 (a b c d : ℝ) : RenewalResolution.c581 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 225*c + 49*d + (-484)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert582 (a b c d : ℝ) : RenewalResolution.c582 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 5*d + (-152)*(atlasHarmonic a d)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 225*c + 49*d + (-484)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert583 (a b c d : ℝ) : RenewalResolution.c583 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 256*a + 49*d + (-529)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + 961*d + (-7600)*(atlasHarmonic a d) + (-4636)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert584 (a b c d : ℝ) : RenewalResolution.c584 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 361*b + 144*d + (-961)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert585 (a b c d : ℝ) : RenewalResolution.c585 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 49*a + 25*d + (-144)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 784*b + 361*d + (-2209)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4332)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert586 (a b c d : ℝ) : RenewalResolution.c586 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 49*a + 25*d + (-144)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 121*b + 36*d + (-289)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 121*c + 81*d + (-400)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert589 (a b c d : ℝ) : RenewalResolution.c589 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ 49*a + 25*b + (-144)*(atlasHarmonic a b)) ∨ ¬(0 ≤ 196*a + 25*d + (-361)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 4*b + 1*d + (-9)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*c + 16*d + (-169)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a b) + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 405*a + 405*b + 405*c + 405*d + (-2128)*(atlasHarmonic b d) + (-760)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]

set_option maxHeartbeats 0 in
private theorem cert590 (a b c d : ℝ) : RenewalResolution.c590 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ ¬(0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-223)*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert591 (a b c d : ℝ) : RenewalResolution.c591 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 7629847801*a + 119224561*d + (-9656599824)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 405*a + 405*b + (-811)*c + 405*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + 657*d + (-7600)*(atlasHarmonic a d) + (-4332)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert592 (a b c d : ℝ) : RenewalResolution.c592 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 1369*a + 25*d + (-1764)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*c + 1*d + (-36)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + (-223)*b + 81*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert593 (a b c d : ℝ) : RenewalResolution.c593 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 196*a + 25*d + (-361)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 567*a + 567*b + 567*c + 187*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 9*a + (-29)*b + 9*c + 9*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert594 (a b c d : ℝ) : RenewalResolution.c594 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 1*a + (-1)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1681*b + 25*d + (-2116)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 243*a + 243*b + 15*c + (-23)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert595 (a b c d : ℝ) : RenewalResolution.c595 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 64*a + 25*c + (-169)*(atlasHarmonic a c)) ∨ ¬(0 ≤ 25*b + 4*d + (-49)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 5*d + (-9)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-304)*(atlasHarmonic a c) + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ 27*a + 27*b + (-49)*c + 27*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert596 (a b c d : ℝ) : RenewalResolution.c596 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ ¬(0 ≤ 243*a + 243*b + (-707)*c + 243*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert599 (a b c d : ℝ) : RenewalResolution.c599 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 729*a + 4*d + (-841)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 5*b + 81*c + 81*d + (-152)*(atlasHarmonic c d) + (-152)*(atlasHarmonic d d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert601 (a b c d : ℝ) : RenewalResolution.c601 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 36*a + 1*d + (-49)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + 847*d + (-7600)*(atlasHarmonic a d) + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert604 (a b c d : ℝ) : RenewalResolution.c604 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 1*d + (-16)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 961*c + 225*d + (-2116)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 567*a + 567*b + 567*c + (-345)*d + (-1216)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert605 (a b c d : ℝ) : RenewalResolution.c605 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 49*b + 25*d + (-144)*(atlasHarmonic b d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 729*a + 729*b + 45*c + 729*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 43*b + 43*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert606 (a b c d : ℝ) : RenewalResolution.c606 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1*b + 1*c + (-4)*(atlasHarmonic b c)) ∨ ¬(0 ≤ 49*c + 16*d + (-121)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b c) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + (-147)*b + 81*c + 81*d + (-152)*(atlasHarmonic c d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8]

set_option maxHeartbeats 0 in
private theorem cert607 (a b c d : ℝ) : RenewalResolution.c607 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 9*a + 1*d + (-16)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 25*a + 1*d + (-36)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 1*d + (-2)*(atlasHarmonic d d)) ∨ (0 ≤ 81*a + 81*b + 5*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic d d)) ∨ (0 ≤ (-1)*a)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert608 (a b c d : ℝ) : RenewalResolution.c608 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ 4*a + 1*d + (-9)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 289*b + 121*d + (-784)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 49*c + 25*d + (-144)*(atlasHarmonic c d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 2025*d + (-7600)*(atlasHarmonic a d) + (-4636)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7]

set_option maxHeartbeats 0 in
private theorem cert611 (a b c d : ℝ) : RenewalResolution.c611 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 3025*a + 64*d + (-3969)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic a d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert612 (a b c d : ℝ) : RenewalResolution.c612 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ ¬(0 ≤ (-1)*c + 1*d) ∨ ¬(0 ≤ 169*a + 25*d + (-324)*(atlasHarmonic a d)) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 324*a + 324*b + 324*c + 115*d + (-703)*(atlasHarmonic a d) + (-1216)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + 311*d + (-1634)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert613 (a b c d : ℝ) : RenewalResolution.c613 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-242)*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert614 (a b c d : ℝ) : RenewalResolution.c614 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ ¬(0 ≤ (-1)*b + 1*c) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ ¬(0 ≤ 81*a + 81*b + (-242)*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert615 (a b c d : ℝ) : RenewalResolution.c615 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + 81*b + 81*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert616 (a b c d : ℝ) : RenewalResolution.c616 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 5*b + 5*c + 5*d) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert617 (a b c d : ℝ) : RenewalResolution.c617 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-166)*a + 81*b + 5*c + 81*d) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert618 (a b c d : ℝ) : RenewalResolution.c618 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 5*d) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 162*a + (-9)*b + 10*c + 10*d) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert619 (a b c d : ℝ) : RenewalResolution.c619 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ (0 ≤ (-1)*a) ∨ ¬(0 ≤ 9*b + 4*d + (-25)*(atlasHarmonic b d)) ∨ (0 ≤ 5*a + 5*b + 81*c + (-71)*d) ∨ (0 ≤ 81*a + 81*b + (-147)*c + 81*d + (-152)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 81*a + 43*b + (-109)*c + 43*d + (-76)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert621 (a b c d : ℝ) : RenewalResolution.c621 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 529*c + 289*d + (-1600)*(atlasHarmonic c d)) ∨ (0 ≤ 405*a + 405*b + (-811)*c + 405*d) ∨ ¬(0 ≤ 289*b + 36*d + (-529)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 6*a + 6*b + (-13)*c + 6*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert624 (a b c d : ℝ) : RenewalResolution.c624 (interpret a b c d) := by
  change ¬(0 ≤ (-1)*a + 1*b) ∨ (0 ≤ (-1)*a) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ ¬(0 ≤ 961*b + 81*d + (-1600)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-166)*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-996)*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert627 (a b c d : ℝ) : RenewalResolution.c627 (interpret a b c d) := by
  change (0 ≤ (-679)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 9*a + (-2)*d) ∨ (0 ≤ 81*a + 81*b + 81*c + (-71)*d) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-456)*(atlasHarmonic b c)) ∨ (0 ≤ 5*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 100*b + 49*c + (-289)*(atlasHarmonic b c))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert628 (a b c d : ℝ) : RenewalResolution.c628 (interpret a b c d) := by
  change (0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-304)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 81*d + (-152)*(atlasHarmonic a d) + (-152)*(atlasHarmonic b d) + (-304)*(atlasHarmonic c d)) ∨ (0 ≤ 81*a + 81*b + 81*c + 5*d + (-152)*(atlasHarmonic b d) + (-152)*(atlasHarmonic c d)) ∨ ¬(0 ≤ 81*a + 81*b + 81*c + 5*d + (-304)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3⟩ := h
  linarith only [v0,v1,v2,v3]

set_option maxHeartbeats 0 in
private theorem cert630 (a b c d : ℝ) : RenewalResolution.c630 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ ¬(0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ (-232)*a + 15*b + 15*c + 15*d)
  by_contra! h
  obtain ⟨v0,v1,v2⟩ := h
  linarith only [v0,v1,v2]

set_option maxHeartbeats 0 in
private theorem cert631 (a b c d : ℝ) : RenewalResolution.c631 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ ¬(0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ ¬(0 ≤ 961*b + 81*d + (-1600)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-166)*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1243)*d + (-4332)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert632 (a b c d : ℝ) : RenewalResolution.c632 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ ¬(0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ (-527)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2⟩ := h
  linarith only [v0,v1,v2]

set_option maxHeartbeats 0 in
private theorem cert634 (a b c d : ℝ) : RenewalResolution.c634 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ ¬(0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ ¬(0 ≤ 27*a + 27*b + 27*c + (-49)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert636 (a b c d : ℝ) : RenewalResolution.c636 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ ¬(0 ≤ 81*a + (-52)*b + 5*c + 5*d) ∨ (0 ≤ 243*a + (-1049)*b + 243*c + 243*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert637 (a b c d : ℝ) : RenewalResolution.c637 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ (0 ≤ 243*a + 243*b + 243*c + (-251)*d) ∨ (0 ≤ 81*a + 81*b + (-185)*c + 81*d) ∨ (0 ≤ 3*a + (-16)*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert638 (a b c d : ℝ) : RenewalResolution.c638 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + (-52)*b + 5*c + 5*d) ∨ (0 ≤ (-232)*a + 15*b + 15*c + 15*d) ∨ (0 ≤ 567*a + 567*b + 567*c + (-649)*d) ∨ (0 ≤ 405*a + 405*b + (-887)*c + 405*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert639 (a b c d : ℝ) : RenewalResolution.c639 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ (0 ≤ 27*a + 27*b + 27*c + (-49)*d) ∨ (0 ≤ 243*a + 243*b + (-707)*c + 243*d) ∨ (0 ≤ (-289)*a + 243*b + 243*c + (-213)*d) ∨ (0 ≤ 9*a + (-29)*b + 9*c + 9*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert640 (a b c d : ℝ) : RenewalResolution.c640 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ (0 ≤ (-394)*a + 81*b + 81*c + 81*d) ∨ ¬(0 ≤ (-16)*a + 3*b + 3*c + 3*d)
  by_contra! h
  obtain ⟨v0,v1,v2⟩ := h
  linarith only [v0,v1,v2]

set_option maxHeartbeats 0 in
private theorem cert641 (a b c d : ℝ) : RenewalResolution.c641 (interpret a b c d) := by
  change (0 ≤ (-1)*a) ∨ (0 ≤ 81*a + 81*b + (-71)*c + 5*d) ∨ ¬(0 ≤ 5*a + 81*b + (-71)*c + 5*d)
  by_contra! h
  obtain ⟨v0,v1,v2⟩ := h
  linarith only [v0,v1,v2]

set_option maxHeartbeats 0 in
private theorem cert642 (a b c d : ℝ) : RenewalResolution.c642 (interpret a b c d) := by
  change (0 ≤ 1*a + (-2)*c + 1*d) ∨ ¬(0 ≤ 961*b + 81*d + (-1600)*(atlasHarmonic b d)) ∨ (0 ≤ 243*a + 243*b + 243*c + (-251)*d) ∨ (0 ≤ 6*a + 6*b + (-13)*c + 6*d) ∨ (0 ≤ (-1211)*a + 81*b + 81*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1053)*d + (-4522)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert645 (a b c d : ℝ) : RenewalResolution.c645 (interpret a b c d) := by
  change (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ ¬(0 ≤ 648*a + (-435)*b + 40*c + 40*d) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ (0 ≤ 405*a + 405*b + (-887)*c + 405*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert646 (a b c d : ℝ) : RenewalResolution.c646 (interpret a b c d) := by
  change (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ ¬(0 ≤ 4*a + (-1)*d) ∨ ¬(0 ≤ 648*a + (-435)*b + 40*c + 40*d) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert647 (a b c d : ℝ) : RenewalResolution.c647 (interpret a b c d) := by
  change (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ 648*a + 648*b + 40*c + (-93)*d) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ (0 ≤ (-1211)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert648 (a b c d : ℝ) : RenewalResolution.c648 (interpret a b c d) := by
  change (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ (-232)*a + 15*b + 15*c + 15*d) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ (0 ≤ (-869)*a + 81*b + 81*c + 81*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert649 (a b c d : ℝ) : RenewalResolution.c649 (interpret a b c d) := by
  change (0 ≤ 1*a + (-2)*c + 1*d) ∨ (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ (-232)*a + 15*b + 15*c + 15*d) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ (0 ≤ 243*a + 243*b + 243*c + (-232)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert652 (a b c d : ℝ) : RenewalResolution.c652 (interpret a b c d) := by
  change (0 ≤ 81*a + (-71)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + (-223)*c + 81*d) ∨ (0 ≤ 567*a + 567*b + 35*c + 567*d + (-1216)*(atlasHarmonic a d) + (-2128)*(atlasHarmonic b d)) ∨ (0 ≤ 729*a + 729*b + 729*c + 197*d + (-1520)*(atlasHarmonic a d) + (-2736)*(atlasHarmonic b d)) ∨ ¬(0 ≤ 729*a + 169*d + (-1600)*(atlasHarmonic a d)) ∨ ¬(0 ≤ 9*b + 4*d + (-25)*(atlasHarmonic b d)) ∨ (0 ≤ (-289)*a + 243*b + 243*c + (-213)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5,v6⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5,v6]

set_option maxHeartbeats 0 in
private theorem cert653 (a b c d : ℝ) : RenewalResolution.c653 (interpret a b c d) := by
  change (0 ≤ (-18)*a + 1*b + 1*c + 1*d) ∨ ¬(0 ≤ 35*a + (-8)*d) ∨ ¬(0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 243*a + 243*b + 243*c + (-251)*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3⟩ := h
  linarith only [v0,v1,v2,v3]

set_option maxHeartbeats 0 in
private theorem cert656 (a b c d : ℝ) : RenewalResolution.c656 (interpret a b c d) := by
  change (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ ¬(0 ≤ 81*a + (-52)*b + 5*c + 5*d) ∨ (0 ≤ 81*a + 81*b + (-185)*c + 81*d) ∨ (0 ≤ 81*a + (-413)*b + 81*c + 81*d) ∨ (0 ≤ 405*a + 405*b + (-887)*c + 405*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert657 (a b c d : ℝ) : RenewalResolution.c657 (interpret a b c d) := by
  change (0 ≤ 9*a + 9*b + 9*c + (-10)*d) ∨ (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 648*a + (-435)*b + 40*c + 40*d) ∨ ¬(0 ≤ 81*a + 81*b + (-185)*c + 81*d) ∨ (0 ≤ 405*a + 405*b + (-887)*c + 405*d)
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4⟩ := h
  linarith only [v0,v1,v2,v3,v4]

set_option maxHeartbeats 0 in
private theorem cert659 (a b c d : ℝ) : RenewalResolution.c659 (interpret a b c d) := by
  change (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 648*a + 648*b + 648*c + (-701)*d) ∨ ¬(0 ≤ 961*b + 81*d + (-1600)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-166)*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1243)*d + (-4332)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert660 (a b c d : ℝ) : RenewalResolution.c660 (interpret a b c d) := by
  change (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 648*a + 648*b + 40*c + (-93)*d) ∨ ¬(0 ≤ 961*b + 81*d + (-1600)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-166)*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1243)*d + (-4332)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
private theorem cert661 (a b c d : ℝ) : RenewalResolution.c661 (interpret a b c d) := by
  change (0 ≤ (-341)*a + 20*b + 20*c + 20*d) ∨ (0 ≤ 648*a + (-435)*b + 40*c + 40*d) ∨ ¬(0 ≤ 961*b + 81*d + (-1600)*(atlasHarmonic b d)) ∨ (0 ≤ 81*a + 81*b + (-166)*c + 81*d) ∨ (0 ≤ 2025*a + 2025*b + 2025*c + (-1243)*d + (-4332)*(atlasHarmonic b d)) ∨ (0 ≤ 2025*a + 2025*b + 125*c + 125*d + (-4579)*(atlasHarmonic b d))
  by_contra! h
  obtain ⟨v0,v1,v2,v3,v4,v5⟩ := h
  linarith only [v0,v1,v2,v3,v4,v5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem arithmetic (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hSlowVisitor : SlowVisitor a b c d)
    (hThreeEqual : ThreeEqual a b c d)
    (hSlowGain : SlowGain a b c d)
    (hSlowPositive : SlowPositive a b c d)
    (hFastReturn : FastReturn a b c d)
    (hSlowCut : SlowCut a b c d)
    (hLeader : Leader a b c d)
    (hThird : Third a b c d)
    (hOmit : Omit a b c d)
    (hCoupled : Coupled a b c d)
    (hMidOmit : MidOmit a b c d)
    (hWideOmit : WideOmit a b c d)
    (hMiddleCut : MiddleCut a b c d)
    (hMidpoint : Midpoint a b c d)
    (hHarmonicTeam : HarmonicTeam a b c d)
    (hFurther : Further a b c d)
    (hCrossCase : CrossCase a b c d)
    (hMediumCase : MediumCase a b c d)
    (hBC : BC a b c d)
    (hAbsentBoard : AbsentBoard a b c d)
    (hSilence : Silence a b c d)
    (hPinned : Pinned a b c d)
    : False := by
  exact RenewalResolution.contradiction (interpret a b c d)
    (cert1 a b c d ha hab hbc hcd)
    (cert2 a b c d ha hab hbc hcd)
    (cert3 a b c d ha hab hbc hcd)
    (cert4 a b c d ha hab hbc hcd)
    (cert5 a b c d ha hab hbc hcd)
    (cert6 a b c d ha hab hbc hcd)
    (cert7 a b c d ha hab hbc hcd)
    (cert8 a b c d ha hab hbc hcd)
    (cert10 a b c d ha hab hbc hcd)
    (cert11 a b c d ha hab hbc hcd)
    (cert12 a b c d ha hab hbc hcd)
    (cert13 a b c d ha hab hbc hcd)
    (cert14 a b c d ha hab hbc hcd)
    (cert15 a b c d ha hab hbc hcd)
    (cert16 a b c d ha hab hbc hcd)
    (cert17 a b c d ha hab hbc hcd)
    (cert18 a b c d ha hab hbc hcd)
    (cert19 a b c d ha hab hbc hcd)
    (cert20 a b c d ha hab hbc hcd)
    (cert21 a b c d ha hab hbc hcd)
    (cert22 a b c d ha hab hbc hcd)
    (cert23 a b c d ha hab hbc hcd)
    (cert24 a b c d ha hab hbc hcd)
    (cert25 a b c d ha hab hbc hcd)
    (cert26 a b c d ha hab hbc hcd)
    (cert27 a b c d ha hab hbc hcd)
    (cert28 a b c d ha hab hbc hcd)
    (cert29 a b c d ha hab hbc hcd)
    (cert30 a b c d ha hab hbc hcd)
    (cert31 a b c d ha hab hbc hcd)
    (cert32 a b c d ha hab hbc hcd)
    (cert33 a b c d ha hab hbc hcd)
    (cert34 a b c d ha hab hbc hcd)
    (cert35 a b c d ha hab hbc hcd)
    (cert36 a b c d ha hab hbc hcd)
    (cert37 a b c d ha hab hbc hcd)
    (cert38 a b c d ha hab hbc hcd)
    (cert39 a b c d ha hab hbc hcd)
    (cert40 a b c d ha hab hbc hcd)
    (cert41 a b c d ha hab hbc hcd)
    (cert42 a b c d ha hab hbc hcd)
    (cert43 a b c d ha hab hbc hcd)
    (cert44 a b c d ha hab hbc hcd)
    (cert45 a b c d ha hab hbc hcd)
    (cert46 a b c d ha hab hbc hcd)
    (cert47 a b c d ha hab hbc hcd)
    (cert48 a b c d ha hab hbc hcd)
    (cert49 a b c d ha hab hbc hcd)
    (cert50 a b c d ha hab hbc hcd)
    (cert51 a b c d ha hab hbc hcd)
    (cert52 a b c d ha hab hbc hcd)
    (cert53 a b c d ha hab hbc hcd)
    (cert54 a b c d ha hab hbc hcd)
    (cert55 a b c d ha hab hbc hcd)
    (cert57 a b c d ha hab hbc hcd)
    (cert58 a b c d ha hab hbc hcd)
    (cert59 a b c d ha hab hbc hcd)
    (cert60 a b c d ha hab hbc hcd)
    (cert61 a b c d ha hab hbc hcd)
    (cert62 a b c d ha hab hbc hcd)
    (cert63 a b c d ha hab hbc hcd)
    (cert64 a b c d ha hab hbc hcd)
    (cert65 a b c d ha hab hbc hcd)
    (cert66 a b c d ha hab hbc hcd)
    (cert67 a b c d ha hab hbc hcd)
    (cert68 a b c d ha hab hbc hcd)
    (cert69 a b c d ha hab hbc hcd)
    (cert70 a b c d ha hab hbc hcd)
    (cert71 a b c d ha hab hbc hcd)
    (cert72 a b c d ha hab hbc hcd)
    (cert73 a b c d ha hab hbc hcd)
    (cert74 a b c d ha hab hbc hcd)
    (cert75 a b c d ha hab hbc hcd)
    (cert76 a b c d ha hab hbc hcd)
    (cert77 a b c d ha hab hbc hcd)
    (cert78 a b c d ha hab hbc hcd)
    (cert79 a b c d ha hab hbc hcd)
    (cert81 a b c d ha hab hbc hcd)
    (cert82 a b c d ha hab hbc hcd)
    (cert83 a b c d ha hab hbc hcd)
    (cert84 a b c d ha hab hbc hcd)
    (cert85 a b c d ha hab hbc hcd)
    (cert86 a b c d hSlowVisitor)
    (cert87 a b c d hThreeEqual)
    (cert89 a b c d hSlowPositive)
    (cert90 a b c d hFastReturn)
    (cert91 a b c d hSlowCut)
    (cert92 a b c d)
    (cert94 a b c d)
    (cert95 a b c d)
    (cert96 a b c d)
    (cert97 a b c d)
    (cert98 a b c d)
    (cert99 a b c d)
    (cert100 a b c d)
    (cert101 a b c d)
    (cert102 a b c d)
    (cert103 a b c d)
    (cert104 a b c d)
    (cert105 a b c d ha hab hbc hcd)
    (cert106 a b c d ha hab hbc hcd)
    (cert107 a b c d ha hab hbc hcd)
    (cert109 a b c d ha hab hbc hcd)
    (cert110 a b c d ha hab hbc hcd)
    (cert112 a b c d ha hab hbc hcd)
    (cert113 a b c d ha hab hbc hcd)
    (cert114 a b c d ha hab hbc hcd)
    (cert115 a b c d hLeader)
    (cert116 a b c d hThird)
    (cert118 a b c d)
    (cert119 a b c d)
    (cert120 a b c d)
    (cert121 a b c d hFurther)
    (cert122 a b c d hCrossCase)
    (cert123 a b c d hMediumCase)
    (cert124 a b c d)
    (cert125 a b c d)
    (cert126 a b c d hBC)
    (cert127 a b c d ha hab hbc hcd)
    (cert128 a b c d)
    (cert129 a b c d hCoupled)
    (cert132 a b c d)
    (cert134 a b c d)
    (cert136 a b c d hMiddleCut)
    (cert139 a b c d ha hab hbc hcd)
    (cert140 a b c d ha hab hbc hcd)
    (cert141 a b c d ha hab hbc hcd)
    (cert142 a b c d hSilence)
    (cert143 a b c d hPinned)
    (cert146 a b c d)
    (cert148 a b c d hMidpoint)
    (cert149 a b c d)
    (cert150 a b c d)
    (cert153 a b c d ha hab hbc hcd)
    (cert155 a b c d ha hab hbc hcd)
    (cert157 a b c d ha hab hbc hcd)
    (cert158 a b c d)
    (cert159 a b c d)
    (cert160 a b c d)
    (cert161 a b c d)
    (cert163 a b c d)
    (cert164 a b c d)
    (cert166 a b c d)
    (cert167 a b c d)
    (cert168 a b c d)
    (cert169 a b c d)
    (cert170 a b c d)
    (cert171 a b c d hHarmonicTeam)
    (cert173 a b c d)
    (cert174 a b c d ha hab hbc hcd)
    (cert175 a b c d ha hab hbc hcd)
    (cert177 a b c d ha hab hbc hcd)
    (cert178 a b c d ha hab hbc hcd)
    (cert180 a b c d ha hab hbc hcd)
    (cert181 a b c d ha hab hbc hcd)
    (cert182 a b c d ha hab hbc hcd)
    (cert183 a b c d ha hab hbc hcd)
    (cert184 a b c d ha hab hbc hcd)
    (cert187 a b c d ha hab hbc hcd)
    (cert189 a b c d ha hab hbc hcd)
    (cert190 a b c d ha hab hbc hcd)
    (cert193 a b c d)
    (cert194 a b c d)
    (cert195 a b c d)
    (cert196 a b c d)
    (cert197 a b c d)
    (cert198 a b c d)
    (cert199 a b c d)
    (cert200 a b c d)
    (cert207 a b c d)
    (cert208 a b c d)
    (cert209 a b c d)
    (cert211 a b c d)
    (cert213 a b c d)
    (cert214 a b c d)
    (cert216 a b c d)
    (cert217 a b c d)
    (cert218 a b c d)
    (cert219 a b c d)
    (cert220 a b c d)
    (cert221 a b c d)
    (cert222 a b c d)
    (cert223 a b c d)
    (cert225 a b c d)
    (cert226 a b c d)
    (cert227 a b c d)
    (cert230 a b c d)
    (cert233 a b c d)
    (cert235 a b c d)
    (cert236 a b c d)
    (cert237 a b c d)
    (cert238 a b c d)
    (cert239 a b c d)
    (cert240 a b c d)
    (cert241 a b c d)
    (cert242 a b c d)
    (cert243 a b c d)
    (cert245 a b c d)
    (cert246 a b c d)
    (cert247 a b c d)
    (cert248 a b c d)
    (cert249 a b c d)
    (cert250 a b c d)
    (cert253 a b c d)
    (cert255 a b c d)
    (cert256 a b c d)
    (cert257 a b c d)
    (cert258 a b c d)
    (cert259 a b c d)
    (cert260 a b c d)
    (cert261 a b c d)
    (cert262 a b c d)
    (cert263 a b c d)
    (cert264 a b c d)
    (cert266 a b c d)
    (cert267 a b c d)
    (cert268 a b c d)
    (cert269 a b c d)
    (cert271 a b c d)
    (cert273 a b c d)
    (cert274 a b c d)
    (cert276 a b c d)
    (cert277 a b c d)
    (cert278 a b c d)
    (cert280 a b c d)
    (cert281 a b c d)
    (cert283 a b c d)
    (cert284 a b c d)
    (cert285 a b c d)
    (cert286 a b c d)
    (cert287 a b c d)
    (cert288 a b c d)
    (cert289 a b c d)
    (cert291 a b c d)
    (cert292 a b c d)
    (cert293 a b c d)
    (cert294 a b c d)
    (cert295 a b c d)
    (cert296 a b c d)
    (cert297 a b c d)
    (cert298 a b c d)
    (cert299 a b c d)
    (cert303 a b c d)
    (cert304 a b c d)
    (cert305 a b c d)
    (cert306 a b c d)
    (cert307 a b c d)
    (cert308 a b c d)
    (cert309 a b c d)
    (cert310 a b c d)
    (cert312 a b c d)
    (cert314 a b c d)
    (cert316 a b c d)
    (cert317 a b c d)
    (cert319 a b c d)
    (cert323 a b c d)
    (cert324 a b c d)
    (cert325 a b c d)
    (cert326 a b c d)
    (cert327 a b c d)
    (cert328 a b c d)
    (cert329 a b c d)
    (cert333 a b c d)
    (cert334 a b c d)
    (cert335 a b c d)
    (cert337 a b c d)
    (cert339 a b c d)
    (cert341 a b c d)
    (cert342 a b c d)
    (cert343 a b c d)
    (cert347 a b c d)
    (cert353 a b c d)
    (cert354 a b c d)
    (cert355 a b c d)
    (cert356 a b c d)
    (cert357 a b c d)
    (cert358 a b c d)
    (cert359 a b c d)
    (cert361 a b c d)
    (cert362 a b c d)
    (cert363 a b c d)
    (cert364 a b c d)
    (cert365 a b c d)
    (cert366 a b c d)
    (cert367 a b c d)
    (cert368 a b c d)
    (cert369 a b c d)
    (cert372 a b c d)
    (cert375 a b c d)
    (cert376 a b c d)
    (cert378 a b c d)
    (cert379 a b c d)
    (cert382 a b c d)
    (cert383 a b c d)
    (cert384 a b c d)
    (cert387 a b c d)
    (cert388 a b c d)
    (cert390 a b c d)
    (cert392 a b c d)
    (cert393 a b c d)
    (cert396 a b c d)
    (cert397 a b c d)
    (cert398 a b c d)
    (cert399 a b c d)
    (cert401 a b c d)
    (cert402 a b c d)
    (cert403 a b c d)
    (cert404 a b c d)
    (cert407 a b c d)
    (cert409 a b c d)
    (cert410 a b c d)
    (cert412 a b c d)
    (cert414 a b c d)
    (cert416 a b c d)
    (cert418 a b c d)
    (cert420 a b c d)
    (cert421 a b c d)
    (cert422 a b c d)
    (cert423 a b c d)
    (cert424 a b c d)
    (cert430 a b c d)
    (cert431 a b c d)
    (cert435 a b c d)
    (cert436 a b c d)
    (cert437 a b c d)
    (cert439 a b c d)
    (cert440 a b c d)
    (cert441 a b c d)
    (cert442 a b c d)
    (cert447 a b c d)
    (cert448 a b c d)
    (cert449 a b c d)
    (cert450 a b c d)
    (cert451 a b c d)
    (cert452 a b c d)
    (cert453 a b c d)
    (cert455 a b c d)
    (cert456 a b c d)
    (cert457 a b c d)
    (cert458 a b c d)
    (cert462 a b c d)
    (cert463 a b c d)
    (cert464 a b c d)
    (cert465 a b c d)
    (cert466 a b c d)
    (cert467 a b c d)
    (cert469 a b c d)
    (cert470 a b c d)
    (cert471 a b c d)
    (cert472 a b c d)
    (cert473 a b c d)
    (cert475 a b c d)
    (cert476 a b c d)
    (cert477 a b c d)
    (cert478 a b c d)
    (cert479 a b c d)
    (cert481 a b c d)
    (cert483 a b c d)
    (cert484 a b c d)
    (cert488 a b c d)
    (cert489 a b c d)
    (cert490 a b c d)
    (cert491 a b c d)
    (cert492 a b c d)
    (cert493 a b c d)
    (cert494 a b c d)
    (cert495 a b c d)
    (cert496 a b c d)
    (cert497 a b c d)
    (cert498 a b c d)
    (cert499 a b c d)
    (cert500 a b c d)
    (cert501 a b c d)
    (cert502 a b c d)
    (cert503 a b c d)
    (cert504 a b c d)
    (cert506 a b c d)
    (cert507 a b c d)
    (cert508 a b c d)
    (cert509 a b c d)
    (cert510 a b c d)
    (cert513 a b c d)
    (cert514 a b c d)
    (cert515 a b c d)
    (cert516 a b c d)
    (cert517 a b c d)
    (cert518 a b c d)
    (cert519 a b c d)
    (cert520 a b c d)
    (cert521 a b c d)
    (cert522 a b c d)
    (cert523 a b c d)
    (cert524 a b c d)
    (cert525 a b c d)
    (cert527 a b c d)
    (cert528 a b c d)
    (cert529 a b c d)
    (cert530 a b c d)
    (cert531 a b c d)
    (cert535 a b c d)
    (cert537 a b c d)
    (cert538 a b c d)
    (cert539 a b c d)
    (cert542 a b c d)
    (cert543 a b c d)
    (cert544 a b c d)
    (cert545 a b c d)
    (cert546 a b c d)
    (cert550 a b c d)
    (cert551 a b c d)
    (cert552 a b c d)
    (cert553 a b c d)
    (cert556 a b c d)
    (cert557 a b c d)
    (cert559 a b c d)
    (cert560 a b c d)
    (cert561 a b c d)
    (cert562 a b c d)
    (cert564 a b c d)
    (cert567 a b c d)
    (cert568 a b c d)
    (cert569 a b c d)
    (cert570 a b c d)
    (cert571 a b c d)
    (cert573 a b c d)
    (cert576 a b c d)
    (cert580 a b c d)
    (cert581 a b c d)
    (cert582 a b c d)
    (cert583 a b c d)
    (cert584 a b c d)
    (cert585 a b c d)
    (cert586 a b c d)
    (cert589 a b c d)
    (cert590 a b c d)
    (cert591 a b c d)
    (cert592 a b c d)
    (cert593 a b c d)
    (cert594 a b c d)
    (cert595 a b c d)
    (cert596 a b c d)
    (cert599 a b c d)
    (cert601 a b c d)
    (cert604 a b c d)
    (cert605 a b c d)
    (cert606 a b c d)
    (cert607 a b c d)
    (cert608 a b c d)
    (cert611 a b c d)
    (cert612 a b c d)
    (cert613 a b c d)
    (cert614 a b c d)
    (cert615 a b c d)
    (cert616 a b c d)
    (cert617 a b c d)
    (cert618 a b c d)
    (cert619 a b c d)
    (cert621 a b c d)
    (cert624 a b c d)
    (cert627 a b c d)
    (cert628 a b c d)
    (cert630 a b c d)
    (cert631 a b c d)
    (cert632 a b c d)
    (cert634 a b c d)
    (cert636 a b c d)
    (cert637 a b c d)
    (cert638 a b c d)
    (cert639 a b c d)
    (cert640 a b c d)
    (cert641 a b c d)
    (cert642 a b c d)
    (cert645 a b c d)
    (cert646 a b c d)
    (cert647 a b c d)
    (cert648 a b c d)
    (cert649 a b c d)
    (cert652 a b c d)
    (cert653 a b c d)
    (cert656 a b c d)
    (cert657 a b c d)
    (cert659 a b c d)
    (cert660 a b c d)
    (cert661 a b c d)

end Patrolling.RenewalCoefficient
