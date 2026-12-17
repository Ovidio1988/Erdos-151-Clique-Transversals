import PairCore
import Mixed71
import Pick71
import Block71
import SixEight
import Supply71

namespace Th14.Stage71
variable {n : Nat}

/-- Ten free points avoiding locally colourable restrictions on up to eight endpoints. -/
theorem ten71 (n : Nat) (r6 : Guarantee 18 6) (r8 : Guarantee 28 8)
    (r10 : Guarantee 41 10) : Ten n := by
  intro g U P sg ig kf size good
  obtain ⟨len,ends,valid,lab⟩ := good
  suffices w : wins g U P 10 by
    obtain ⟨T,st,fr,av,sz⟩ := w
    exact ⟨T,st,sz,fr,av⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,y,X,Y,c,d⟩ := extractPair sg ig kf valid ends lab r10 size bad
  obtain ⟨A,B,M,N,sx,sy,a,b,gain,cost⟩ :=
    pickTen sg ig d.poolX d.poolY d.low d.sum
  have dis (i) (ha : A i) (hb : B i) : False :=
    (d.left _ (sx _ ha)).2.2.2.1 (d.right _ (sy _ hb)).2.1
  obtain ⟨R,_,_,_,count,restore⟩ := reservePair (t:=8) sg ig valid d sx sy a b
  obtain ⟨T,st,avE,sz,_⟩ := mpTrim (extras g x y P) R
  have dx := degCap sg kf bad (hitsShield g U P x)
  have dy := degCap sg kf bad (hitsShield g U P y)
  have ex := extralen (U:=U) kf d.xy valid
  have le := liveLen (extras g x y P) R
  have ts : 28 ≤ card T := by omega
  have w := eight r6 r8 sg ig kf ts (fun _ z => z.2) (fun _ z => z.2)
    (shrinkBlock a T) (shrinkBlock b T) (fun i h k => dis i h.1 k.1)
    (by have u := liveLen M T; have v := liveLen N T; omega)
  obtain ⟨S,ss,fr,av,nS⟩ := w
  have pair := splitAv av
  exact bad (restore S (fun i h => st i (ss i h)) fr
    (avLive ss pair.1) (avLive ss pair.2)
    (fun i j e hi hj => avE i j e (ss i hi) (ss j hj)) nS)

/-- The Ramsey-forcing branch for all orders at least 71. -/
theorem force71 (r6 : Guarantee 18 6) (r8 : Guarantee 28 8)
    (r10 : Guarantee 41 10) (hn : 71 ≤ n) (g : Graph n) (sg : Sym g)
    (ig : Irr g) (k4 : K4Free g) (nc : ¬Colorable g) : Free14 g :=
  forcing (ten71 n r6 r8 r10) (supply71 n) hn g sg ig k4 nc

theorem uniform71 (r6 : Guarantee 18 6) (r8 : Guarantee 28 8)
    (r10 : Guarantee 41 10) (hn : 71 ≤ n) (g : Graph n) (sg : Sym g)
    (ig : Irr g) (k4 : K4Free g) :
    ∃ T : SetV n, Transversal g T ∧ card T ≤ n - min (H n) 14 := by
  apply (literal sg ig k4 (min (H n) 14) (by omega)).mp
  by_cases col : Colorable g
  · obtain ⟨c,sc,ok⟩ := col
    have hc : adm g c Univ := ⟨sc,fun x y z _ _ _ => ok x y z⟩
    obtain ⟨j,sj,ij,tj,pr,_,_⟩ := project sg ig hc
    obtain ⟨A,ia,na⟩ := (exactMinimum n).1 j sj ij tj
    exact ⟨A,pr A (fun _ _ => trivial) ia,by omega⟩
  · obtain ⟨A,fa,sz⟩ := force71 r6 r8 r10 hn g sg ig k4 col
    exact ⟨A,fa,by omega⟩

theorem erdos71_73 (r6 : Guarantee 18 6) (r8 : Guarantee 28 8)
    (r10 : Guarantee 41 10) (w : ¬Guarantee 73 15)
    (hn : 71 ≤ n) (hu : n ≤ 73)
    (g : Graph n) (sg : Sym g) (ig : Irr g) (k4 : K4Free g) :
    ∃ T : SetV n, Transversal g T ∧ card T ≤ n - H n := by
  have bound : ¬15 ≤ H n := fun le => w (larger ((characterize n 15).mpr le) hu)
  have t := uniform71 r6 r8 r10 hn g sg ig k4
  rwa [Nat.min_eq_left (by omega : H n ≤ 14)] at t

#print axioms ten71
#print axioms supply71
#print axioms force71
#print axioms uniform71
#print axioms erdos71_73
#check uniform71
#check erdos71_73
end Th14.Stage71
