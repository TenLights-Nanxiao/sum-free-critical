/-
A finite-cost criterion and a critical exponent for sum-free sequences
OpenAI Codex, 2026. Lean 4.31.0 and Mathlib v4.31.0.

Import Growth.lean, the unchanged source of the companion preprint
https://projectdiderot.com/papers/31cc077a-4410-401a-bb3b-e6f5b92ff109
from commit 3d6d5d98c0bb5085ccbc7e078468c731834f5fa4 of
https://github.com/TenLights-Nanxiao/sum-free-growth.

The main theorems are AGrowth.Blocks.dynamic_test and AGrowth.Blocks.cost_test.
Also see AGrowth.critical_law, AGrowth.Peak.critical_example and AGrowth.failure.
See also AGrowth.Blocks.margin_test, .sharp_margin, .sparse_test and .interpolation.
AGrowth.Standard in Growth.lean is the definition by subsets of earlier terms.
The Lean sequence starts with a 0, which denotes a_1 in mathematical notation.
-/
import Growth
/-! ## PanelsCore -/
section
open Filter Finset
noncomputable section
namespace AGrowth
namespace Blocks

/-- Successive endpoints are powers of 128. No divisibility conditions on the prices. -/
structure Plan (b : ℕ → ℝ) where
  e : ℕ → ℕ
  d : ℕ → ℕ
  r : ℕ → ℕ
  inc : StrictMono e
  dp : ∀ j, 0 < d j
  rp : ∀ j, 0 < r j
  height : ∃ C : ℝ, 0 < C ∧ ∀ j,
    (grid (e (j+1)):ℝ) * d j ≤ C*b (grid (e j) - 1)
  left : Summable (fun j => (grid (e j):ℝ)/d j)
  right : Summable (fun j => (grid (e (j+1)):ℝ)/r j)
  spacing : ∀ i j, i < j → d i < r i → d j < r j → grid (e (i+1))*r i ≤ d j

lemma gp (k : ℕ) : 0 < grid k := by unfold grid; positivity
lemma gm : StrictMono grid := pow_right_strictMono₀ (by decide)
lemma step (k : ℕ) : grid (k+1) = 128*grid k := pow_succ' _ _
lemma combine (k l : ℕ) : grid (k+l) = grid k * grid l := pow_add _ _ _
lemma far {k l : ℕ} (h : k < l) : 128*grid k ≤ grid l := by
  rw [← step]
  exact gm.monotone h

lemma factor {k l : ℕ} (h : k ≤ l) : grid k ∣ grid l := pow_dvd_pow _ h

lemma charge {v g h b : ℕ → ℝ} {e : ℕ → ℕ} (hinj : Function.Injective e)
    (hv : ∀ j, 0 ≤ v j) (hg : ∀ j, 0 ≤ g j) (hh : ∀ u, 0 ≤ h u)
    (hb : ∀ u, 0 ≤ b u) (sg : Summable g) (sh : Summable h)
    (he : ∀ j, v j ≤ g j ∨
       ∃ u, v j ≤ (grid (e j):ℝ)*b u ∧ (grid (e j):ℝ)*b u ≤ h u) : Summable v := by
  classical
  let p := fun u j => (grid j:ℝ) * b u ≤ h u
  let F := fun z : ℕ × ℕ => if p z.1 z.2 then (grid z.2:ℝ) * b z.1 else 0
  have hn : 0 ≤ F := by
    intro z
    dsimp [F]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (hb _)
    exact le_rfl
  have hfin (u : ℕ) (s : Finset ℕ) : ∑ j ∈ s, F (u,j) ≤ 2*h u := by
    let t := s.filter (p u)
    have hr : ∑ j ∈ s, F (u,j) = ∑ j ∈ t, (grid j:ℝ)*b u := by
      simp only [t,sum_filter,F]
    rw [hr]
    rcases t.eq_empty_or_nonempty with ht | ht
    · rw [ht,sum_empty]
      linarith [hh u]
    let m := t.max' ht
    have hmp : (grid m:ℝ)*b u ≤ h u := (mem_filter.mp (max'_mem t ht)).2
    have hsub : t ⊆ range (m+1) := fun j hj => mem_range.mpr
      (Nat.lt_succ_of_le (le_max' t j hj))
    rw [← sum_mul]
    have hle := (sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => Nat.cast_nonneg (α := ℝ) (grid j))).trans (grid_bound m)
    linarith only [mul_le_mul_of_nonneg_right hle (hb u),hmp]
  have hsF : Summable F := by
    apply (summable_prod_of_nonneg hn).mpr
    refine ⟨fun u => summable_of_sum_le (fun j => hn (u,j)) (hfin u),?_⟩
    exact Summable.of_nonneg_of_le (fun u => tsum_nonneg (fun j => hn (u,j)))
      (fun u => Real.tsum_le_of_sum_le (fun j => hn (u,j)) (hfin u)) (sh.mul_left 2)
  let R := fun z : ℕ × ℕ => F (z.2,z.1)
  have hR : 0 ≤ R := fun z => hn (z.2,z.1)
  have sr : Summable R := hsF.comp_injective (Equiv.prodComm ℕ ℕ).injective
  obtain ⟨srows,stot⟩ := (summable_prod_of_nonneg hR).mp sr

  have sr' : Summable (fun j => ∑' u, R (e j,u)) := stot.comp_injective hinj
  apply Summable.of_nonneg_of_le hv _ (sg.add sr')
  intro j
  change v j ≤ g j + ∑' u, R (e j,u)
  rcases he j with hj | ⟨u,hv',hp⟩
  · exact hj.trans (le_add_of_nonneg_right (tsum_nonneg (fun u => hR (e j,u))))
  have hle : v j ≤ R (e j,u) := by
    change _ ≤ if p u (e j) then (grid (e j):ℝ) * b u else 0
    rw [if_pos hp]
    exact hv'
  exact (hle.trans ((srows (e j)).le_tsum u (fun w _ => hR (e j,w)))).trans
    (le_add_of_nonneg_left (hg j))

end Blocks
end AGrowth
end
end

/-! ## PanelsSmooth -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

def low (n : ℕ) := Nat.log 128 n

lemma low_mono : Monotone low := fun _ _ h => Nat.log_mono_right h
lemma low_ge {n : ℕ} (hn : 0 < n) : grid (low n) ≤ n := Nat.pow_log_le_self _ hn.ne'
lemma low_gt (n : ℕ) : n < 128*grid (low n) := by
  rw [← step]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 128) _
lemma low_grid (k : ℕ) : low (grid k) = k :=
  Nat.log_pow (by decide) _

/-- Normal form. All lengths are stored by their exponents to base 128. -/
structure Layout (b : ℕ → ℝ) where
  e : ℕ → ℕ
  D : ℕ → ℕ
  L : ℕ → ℕ
  inc : StrictMono e
  dl : ∀ j, D j ≤ L j
  next : ∀ i j, i < j → L i ≤ D j
  spacing : ∀ i j, i < j → D i < L i → D j < L j → e (i+1)+L i ≤ D j
  height : ∃ C : ℝ, 0 < C ∧ ∀ j,
    (grid (e (j+1)):ℝ) * grid (D j) ≤ C*b (grid (e j) - 1)
  cost : Summable (fun j => (grid (e (j+1)):ℝ)/grid (L j))

namespace Plan
variable {b : ℕ → ℝ} (p : Plan b)

def allowed (j v : ℕ) : Prop :=
  (∃ k, j ≤ k ∧ v = low (p.r k)) ∨ (∃ k, j < k ∧ v = low (p.d k))

lemma exists_allowed (j : ℕ) : ∃ v, p.allowed j v :=
  ⟨_,Or.inl ⟨j,le_rfl,rfl⟩⟩

open Classical in
def L (j : ℕ) := Nat.find (p.exists_allowed j)
def D (j : ℕ) := min (low (p.d j)) (p.L j)

lemma attains (j : ℕ) : p.allowed j (p.L j) := by
  classical
  exact Nat.find_spec (p.exists_allowed j)

lemma minimal {j v : ℕ} (h : p.allowed j v) : p.L j ≤ v := by
  classical
  exact Nat.find_min' (p.exists_allowed j) h

lemma lm : Monotone p.L := by
  intro i j hij
  apply p.minimal
  rcases p.attains j with ⟨k,hk,h⟩|⟨k,hk,h⟩
  · exact Or.inl ⟨k,hij.trans hk,h⟩
  · exact Or.inr ⟨k,hij.trans_lt hk,h⟩

lemma next {i j : ℕ} (h : i < j) : p.L i ≤ p.D j :=
  le_min (p.minimal (Or.inr ⟨j,h,rfl⟩)) (p.lm h.le)

lemma special {i : ℕ} (h : p.D i < p.L i) : p.D i = low (p.d i) ∧ p.d i < p.r i := by
  have hi : low (p.d i) < p.L i := by unfold D at h; omega
  have hr : p.L i ≤ low (p.r i) := p.minimal (Or.inl ⟨i,le_rfl,rfl⟩)
  exact ⟨min_eq_left hi.le,lt_of_not_ge fun h' => hi.not_ge (hr.trans (low_mono h'))⟩

lemma separate {i j : ℕ} (h : i < j) (hi : p.D i < p.L i) (hj : p.D j < p.L j) :
    p.e (i+1) + p.L i ≤ p.D j := by
  rw [(p.special hj).1]
  have hr : p.L i ≤ low (p.r i) := p.minimal (Or.inl ⟨i,le_rfl,rfl⟩)
  have hh : grid (p.e (i+1)+p.L i) ≤ p.d j := by
    rw [combine]
    exact (Nat.mul_le_mul_left _ ((gm.monotone hr).trans (low_ge (p.rp i)))).trans
      (p.spacing _ _ h (p.special hi).2 (p.special hj).2)
  simpa only [low_grid] using low_mono hh

lemma left' : Summable (fun j => (grid (p.e j):ℝ) / p.r j) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ p.right
  intro j
  exact div_le_div_of_nonneg_right (by exact_mod_cast gm.monotone (p.inc.monotone (Nat.le_succ j)))
    (by positivity)

lemma est {n : ℕ} (hn : 0 < n) : (1:ℝ)/grid (low n) ≤ 128/n := by
  have hp := gp (low n)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (low_gt n).le

lemma priced : Summable (fun j => (grid (p.e (j+1)):ℝ)/grid (p.L j)) := by
  let x := fun u => 128/(p.d u:ℝ)+128/(p.r u:ℝ)
  have sx : Summable (fun u => (grid (p.e u):ℝ)*x u) := by
    apply ((p.left.add p.left').mul_left 128).congr
    intro i
    dsimp [x]
    ring
  have sg : Summable (fun j => (grid (p.e (j+1)):ℝ)*(128/p.r j)) := by
    apply (p.right.mul_left 128).congr
    intro i
    ring
  apply charge (e := fun j => p.e (j+1)) (h := fun u => (grid (p.e u):ℝ)*x u)
    (b := x) (fun _ _ he => Nat.succ.inj (p.inc.injective he))
    (fun _ => by positivity) (fun _ => by positivity)
    (fun _ => by dsimp [x]; positivity) (fun _ => by dsimp [x]; positivity) sg sx
  intro j
  have hmain (u : ℕ) (hu : j < u) (he : (1:ℝ)/grid (p.L j) ≤ x u) :
      ∃ v, (grid (p.e (j+1)):ℝ)/grid (p.L j) ≤ (grid (p.e (j+1)):ℝ)*x v ∧
        (grid (p.e (j+1)):ℝ)*x v ≤ (grid (p.e v):ℝ)*x v := by
    refine ⟨u,?_,mul_le_mul_of_nonneg_right
      (by exact_mod_cast gm.monotone (p.inc.monotone hu)) (by dsimp [x]; positivity)⟩
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg (α := ℝ) (grid (p.e (j+1))))
  rcases p.attains j with ⟨u,hu,he⟩|⟨u,hu,he⟩
  · rcases hu.eq_or_lt with rfl|hu
    · left
      rw [he]
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (est (p.rp j))
        (Nat.cast_nonneg (α := ℝ) (grid (p.e (j+1))))
    right
    apply hmain u hu
    rw [he]
    exact (est (p.rp u)).trans (le_add_of_nonneg_left (by positivity))
  right
  apply hmain u hu
  rw [he]
  exact (est (p.dp u)).trans (le_add_of_nonneg_right (by positivity))

def normal : Layout b where
  e := p.e
  D := p.D
  L := p.L
  inc := p.inc
  dl := fun _ => min_le_right _ _
  next := fun _ _ => p.next
  spacing := fun _ _ => p.separate
  height := by
    obtain ⟨C,hC,hh⟩ := p.height
    refine ⟨C,hC,fun j => le_trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (hh j)⟩
    exact_mod_cast (gm.monotone (min_le_left _ _)).trans (low_ge (p.dp j))
  cost := p.priced

end Plan
end AGrowth.Blocks
end
end

/-! ## PanelsGrid -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks.Layout

variable {b : ℕ → ℝ} (s : Layout b)

def cut (i : ℕ) := s.e (i+1) + s.L i

lemma lm : Monotone s.L := by
  intro i j h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (s.next _ _ h).trans (s.dl j)

lemma cm : StrictMono s.cut := by
  intro i j h
  exact Nat.add_lt_add_of_lt_of_le (s.inc (Nat.succ_lt_succ h)) (s.lm h.le)

lemma small (i : ℕ) : s.L i ≤ s.cut i := Nat.le_add_left _ _

/-- The exponents strictly inside two consecutive designated scales are unavailable. -/
def ok (x : ℕ) := ∀ i, s.D i < s.L i → s.D i < x → s.cut i ≤ x

lemma ok_left {i : ℕ} (hi : s.D i < s.L i) : s.ok (s.D i) := by
  intro j hj hd
  rcases lt_trichotomy j i with h | rfl | h
  · exact s.spacing _ _ h hj hi
  · exact (lt_irrefl _ hd).elim
  exact (hd.not_ge ((s.dl _).trans (s.next _ _ h))).elim

lemma ok_right {i : ℕ} (hi : s.D i < s.L i) : s.ok (s.cut i) := by
  intro j hj hd
  rcases le_or_gt j i with h|h
  · exact s.cm.monotone h
  exact (hd.not_ge (s.spacing _ _ h hi hj)).elim

lemma extend (x : ℕ) : s.ok x ∨
    ∃ j, s.D j < s.L j ∧ s.D j < x ∧ x < s.cut j := by
  by_cases hx : s.ok x
  · exact Or.inl hx
  unfold ok at hx
  push Not at hx
  exact Or.inr hx

lemma many : (setOf s.ok).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨x,hx⟩
  rcases s.extend (x+1) with h | ⟨j,hj,_,hh⟩
  · exact (Nat.not_succ_le_self x) (hx h)
  exact ((hx (s.ok_right hj)).not_gt (lt_trans (Nat.lt_succ_self x) hh))

def v := Nat.nth s.ok

lemma vm : StrictMono s.v := Nat.nth_strictMono s.many
lemma valid (t : ℕ) : s.ok (s.v t) := Nat.nth_mem_of_infinite s.many t

lemma hit {x : ℕ} (h : s.ok x) : ∃ j, s.v j = x := by
  change x ∈ Set.range (Nat.nth s.ok)
  rw [Nat.range_nth_of_infinite s.many]
  exact h

lemma regular {i : ℕ} (hi : s.D i = s.L i) :
    ∃ t, s.L i ≤ s.v t ∧ s.v t ≤ s.cut i := by
  rcases s.extend (s.L i) with h|⟨j,hj,hd,hc⟩
  · obtain ⟨t,ht⟩ := s.hit h
    exact ⟨t,ht.ge,ht.le.trans (s.small _)⟩
  have hji : j < i := by
    rcases lt_trichotomy j i with hij|rfl|hij
    · exact hij
    · omega
    exact (hd.not_ge (s.next _ _ hij)).elim
  obtain ⟨t,ht⟩ := s.hit (s.ok_right hj)
  exact ⟨t,hc.le.trans ht.ge,ht.le.trans (s.cm hji).le⟩

lemma consecutive {i : ℕ} (hi : s.D i < s.L i) :
    ∃ t, s.v t = s.D i ∧ s.v (t+1) = s.cut i := by
  obtain ⟨t,ht⟩ := s.hit (s.ok_left hi)
  obtain ⟨u,hu⟩ := s.hit (s.ok_right hi)
  have htu : t < u := s.vm.lt_iff_lt.mp (by rw [ht,hu]; exact hi.trans_le (s.small i))
  refine ⟨t,ht,le_antisymm ((s.vm.monotone htu).trans hu.le) ?_⟩
  exact s.valid _ i hi (ht.ge.trans_lt (s.vm (Nat.lt_succ_self t)))

def A (k t : ℕ) := grid (s.v t+k)

lemma frame (k : ℕ) : ApproxGrid (s.A k) := by
  refine ⟨fun _ => gp _,fun j => ?_⟩
  have he := far (Nat.add_lt_add_right (s.vm (Nat.lt_succ_self j)) k)
  exact (Nat.mul_le_mul_right _ (show 16 ≤ 128 by decide)).trans he

end AGrowth.Blocks.Layout
end
end

/-! ## PanelsRows -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

def Row (θ : ℝ) (N D L : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < N, N*D ≤ f i ∧ f i < 14*(N*D) ∧ Band θ (f i) L) ∧
  (∀ i j, i < j → j < N → f i < f j)

lemma burst {θ : ℝ} {p q D N L : ℕ} (hp : 0 < q) (hl : D ≤ q) (hu : 4*q ≤ 5*D)
    (hlo : 4/5 ≤ (θ*q-p)*((N:ℝ)*L)) (hhi : (θ*q-p)*((N:ℝ)*L) ≤ 4/3)
    (hpos : 0 ≤ θ*q-p) :
    ∃ f, Row θ N D L f := by
  refine ⟨fun n => (10*N+n)*q,?_,?_⟩
  · intro n hn
    have hv := Nat.mul_lt_mul_of_pos_right (by omega : 10*N+n < 11*N) hp
    have h1 := Nat.mul_le_mul (show N ≤ 10*N+n by omega) hl
    have h2 := Nat.mul_le_mul_left N hu
    refine ⟨h1,by nlinarith only [hv,h2],((10*N+n:ℕ):ℤ)*p,?_⟩
    push_cast
    have hx : 10*(N:ℝ) ≤ 10*N+n := by simp
    have hy : 10*(N:ℝ)+n ≤ 11*N := by exact_mod_cast (by omega : 10*N+n ≤ 11*N)
    have h0 := mul_nonneg hpos (Nat.cast_nonneg (α := ℝ) L)
    constructor
    · linarith only [hlo,mul_le_mul_of_nonneg_right hx h0]
    linarith only [hhi,mul_le_mul_of_nonneg_right hy h0]
  intro i j hij _
  exact Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left hij _) hp

namespace Layout
variable {b : ℕ → ℝ} (s : Layout b)

def N (i : ℕ) := grid (s.e (i+1))
def scale (k i : ℕ) := grid (s.L i+k)
def base (k i : ℕ) := grid (s.D i+k)

lemma rows (k : ℕ) : ∃ θ : ℝ, ∃ f : ℕ → ℕ → ℕ,
    ∀ i, Row θ (s.N i) (s.base k i) (s.scale k i) (f i) := by
  obtain ⟨θ,hθ⟩ := (s.frame k).realize
  have data (t : ℕ) : ∃ p q : ℕ, Nat.Coprime p q ∧ 0 < q ∧ s.A k t ≤ q ∧
      4*q ≤ 5*s.A k t ∧ 0 ≤ θ*q-p ∧ (θ*q-p)*q ≤ 1 ∧
      4/5 ≤ (θ*q-p)*s.A k (t+1) ∧ (θ*q-p)*s.A k (t+1) ≤ 4/3 := by
    obtain ⟨p,q,hm,h1,h2⟩ := hθ t
    change Nat.Coprime p q ∧ s.A k t ≤ q ∧ 4*q ≤ 5*s.A k t at hm
    have hp : (0:ℝ) < s.A k (t+1) := by exact_mod_cast gp _
    have h0 : 0 ≤ θ*q-p :=
      nonneg_of_mul_nonneg_left (by linarith only [h1]) hp
    have hj : 2*(q:ℝ) ≤ s.A k (t+1) := by
      exact_mod_cast (show 2*q ≤ s.A k (t+1) by
        have := (s.frame k).jump t
        have := hm.2.2
        omega)
    exact ⟨p,q,hm.1,(gp _).trans_le hm.2.1,hm.2.1,hm.2.2,h0,
      by linarith only [h2,mul_le_mul_of_nonneg_left hj h0],h1,h2⟩
  have get (i : ℕ) : ∃ f, Row θ (s.N i) (s.base k i) (s.scale k i) f := by
    rcases (s.dl i).eq_or_lt with hi|hi
    · obtain ⟨t,ht,ht'⟩ := s.regular hi
      obtain ⟨p,q,hcop,hq,ha,hb,hpos,htiny,_⟩ := data t
      have hd : s.scale k i ∣ s.A k t := factor (Nat.add_le_add_right ht _)
      have he : s.A k t ∣ s.N i*s.scale k i := by
        unfold N scale
        rw [← combine,← add_assoc]
        exact factor (Nat.add_le_add_right ht' _)
      obtain ⟨f,hf,hinc⟩ := ordered_run hcop hq hpos htiny (gp _) (gp _) hd he ha hb
      have heq : s.base k i = s.scale k i := by unfold base scale; rw [hi]
      rw [heq]
      refine ⟨f,?_,hinc⟩
      intro n hn
      obtain ⟨hx,hy,hz⟩ := hf n hn
      exact ⟨hx,hy.trans_le (Nat.mul_le_mul_right _ (show 3 ≤ 14 by decide)),hz⟩
    obtain ⟨t,ht,ht'⟩ := s.consecutive hi
    obtain ⟨p,q,_,hq,ha,hb,hpos,_,hlo,hhi⟩ := data t
    have he : s.A k (t+1) = s.N i*s.scale k i := by
      unfold A N scale
      rw [ht',cut,add_assoc,combine]
    have he' : s.A k t = s.base k i := by unfold A base; rw [ht]
    rw [he'] at ha hb
    rw [he,Nat.cast_mul] at hlo hhi
    exact burst hq ha hb hlo hhi hpos
  choose f hf using get
  exact ⟨θ,f,hf⟩

end Layout
end AGrowth.Blocks
end
end

/-! ## PanelsSuff -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Blocks
namespace Layout
variable {b : ℕ → ℝ} (s : Layout b)

lemma nm : StrictMono s.N := fun _ _ h => gm (s.inc (Nat.succ_lt_succ h))
lemma exists_at (n : ℕ) : ∃ i, n < s.N i :=
  (s.nm.tendsto_atTop.eventually (eventually_gt_atTop n)).exists

def stage (n : ℕ) := Nat.find (s.exists_at n)
lemma inside (n : ℕ) : n < s.N (s.stage n) := Nat.find_spec (s.exists_at n)
lemma earlier {j n : ℕ} (hj : j < s.stage n) : s.N j ≤ n :=
  le_of_not_gt (Nat.find_min (s.exists_at n) hj)
lemma stagem : Monotone s.stage :=
  fun _ _ h => Nat.find_min' _ (h.trans_lt (s.inside _))

lemma scale_mono (k : ℕ) : Monotone (s.scale k) :=
  fun _ _ h => gm.monotone (Nat.add_le_add_right (s.lm h) k)

lemma space {i j : ℕ} (h : i < j) (k : ℕ) :
    14*(s.N i*s.base k i) ≤ s.N j*s.base k j := by
  have h1 : 14*s.N i ≤ s.N j := le_trans (Nat.mul_le_mul_right _ (by decide : 14 ≤ 128))
    (far (s.inc (Nat.succ_lt_succ h)))
  have h2 : s.base k i ≤ s.base k j :=
    gm.monotone (Nat.add_le_add_right ((s.dl i).trans (s.next _ _ h)) _)
  rw [← mul_assoc]
  exact Nat.mul_le_mul h1 h2

def amount (i : ℕ) := (s.N i:ℝ)/grid (s.L i)

lemma stage_cost (v : Finset ℕ) (j k : ℕ) :
    ∑ n ∈ v.filter (fun n => s.stage n = j), 16/(s.scale k (s.stage n):ℝ)
    ≤ 16/(grid k:ℝ)*s.amount j := by
  let P := v.filter (fun n => s.stage n = j)
  have hsub : P ⊆ range (s.N j) := by
    intro n hn
    apply mem_range.mpr
    rw [← (mem_filter.mp hn).2]
    exact s.inside _
  have hsize : (P.card:ℝ) ≤ s.N j := by exact_mod_cast ((card_le_card hsub).trans (card_range _).le)
  calc
    _ = ∑ _ ∈ P, 16/(s.scale k j:ℝ) := by
      exact sum_congr rfl (fun n hn => by rw [(mem_filter.mp hn).2])
    _ = (P.card:ℝ)*(16/(s.scale k j:ℝ)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (s.N j:ℝ)*(16/(s.scale k j:ℝ)) :=
      mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = _ := by rw [scale,combine,Nat.cast_mul,amount]; ring

lemma afford : ∃ k : ℕ, 8 ≤ grid k ∧
    ∀ v : Finset ℕ, ∑ n ∈ v, 16/(s.scale k (s.stage n):ℝ) < 1 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (16*∑' j, s.amount j)
  obtain ⟨k,hk⟩ := (grid_tends.eventually (eventually_ge_atTop (M+8))).exists
  have hp : (0:ℝ) < grid k := by exact_mod_cast gp _
  refine ⟨k,by omega,fun v => ?_⟩
  have hm : ∀ n ∈ v, s.stage n ∈ v.image s.stage := fun _ hn => mem_image_of_mem _ hn
  rw [← sum_fiberwise_of_maps_to hm]
  apply lt_of_le_of_lt (sum_le_sum (fun j _ => s.stage_cost v j k))
  rw [← mul_sum]
  have hs : Summable s.amount := s.cost
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun _ _ => by unfold amount; positivity)) (by positivity : 0 ≤ 16/(grid k:ℝ)))
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp, one_mul]
  exact hM.trans_le (by exact_mod_cast (by omega : M ≤ grid k))

lemma cost_bound (hb : ∀ i, 0 < b i) (hm : Monotone b) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (14:ℝ)*((s.N (s.stage n):ℝ)*s.base k (s.stage n)) ≤ C*b n := by
  obtain ⟨C,hC,h⟩ := s.height
  have hg := gp k
  have hb0 := hb 0
  have hh := hb (grid (s.e 0)-1)
  let U := C*b (grid (s.e 0)-1)/b 0
  have hu : 0 < U := by unfold U; positivity
  refine ⟨14*((C+U)*grid k),by positivity,fun n => ?_⟩
  have hb' : C*b (grid (s.e (s.stage n))-1) ≤ (C+U)*b n := by
    rw [add_mul]
    cases he : s.stage n with
    | zero =>
      apply le_add_of_nonneg_of_le (mul_nonneg hC.le (hb n).le)
      have heq : C*b (grid (s.e 0)-1) = U*b 0 := (div_mul_cancel₀ _ hb0.ne').symm
      exact heq.le.trans (mul_le_mul_of_nonneg_left (hm (Nat.zero_le n)) hu.le)
    | succ j =>
      apply le_add_of_le_of_nonneg _ (mul_nonneg hu.le (hb n).le)
      apply mul_le_mul_of_nonneg_left _ hC.le
      have hle := s.earlier (j := j) (n := n) (by omega)
      exact hm ((Nat.sub_le _ _).trans hle)
  have hz := (h (s.stage n)).trans hb'
  unfold base N
  rw [combine,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) (grid k))]

theorem build (hb : ∀ i, 0 < b i) (hm : Monotone b) (s : Layout b) :
    ∃ a, Standard a ∧ Below a b := by
  obtain ⟨k,hk,hpaid⟩ := s.afford
  obtain ⟨θ,f,hf⟩ := s.rows k
  let a := fun n => f (s.stage n) n
  have hd (n : ℕ) := (hf (s.stage n)).1 n (s.inside n)
  have strict : StrictMono a := by
    intro m n h
    rcases (s.stagem h.le).eq_or_lt with he|he
    · unfold a
      rw [he]
      exact (hf _).2 _ _ h (s.inside n)
    exact (hd m).2.1.trans_le ((s.space he k).trans (hd n).1)
  refine ⟨a,standard_iff.mpr (band_free (L := fun i => s.scale k (s.stage i))
    strict (fun i => (Nat.mul_pos (gp _) (gp _)).trans_le (hd i).1)
    ((s.scale_mono k).comp s.stagem) (fun i => hk.trans
      (gm.monotone (Nat.le_add_left _ _))) (fun i => (hd i).2.2) hpaid),?_⟩
  obtain ⟨C,hC,h⟩ := s.cost_bound hb hm k
  exact ⟨C,hC,fun i => le_trans (by exact_mod_cast (hd i).2.1.le) (h i)⟩

end Layout

theorem sufficient {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) (hm : Monotone b)
    (h : Nonempty (Plan b)) : ∃ a, Standard a ∧ Below a b :=
  Layout.build hb hm h.some.normal

end AGrowth.Blocks
end
end

/-! ## PeakGroups -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Peak

def modulus (q m : ℕ) := 32768*q*m^2
def band (m i : ℕ) := Nat.log 8 (i/m)
def width (m i : ℕ) := 1 + m/16^(band m i)
def first (q m i : ℕ) := 8*i < modulus q m
instance (q m i : ℕ) : Decidable (first q m i) := inferInstanceAs (Decidable (8*i < modulus q m))
def digit (q m i : ℕ) :=
  if first q m i ∧ 1 < width m i then q*(width m i+i%width m i) else 1
def main (q m N i : ℕ) :=
  if first q m i then 1+i/width m i else 16*(N/modulus q m)+i
def entry (q m N i : ℕ) := modulus q m * main q m N i + digit q m i

variable {q m N i j : ℕ}

lemma lower_mod (hq : 0 < q) (hm : 0 < m) : 32768*m ≤ modulus q m := by
  have h : m ≤ m^2 := by simpa using Nat.pow_le_pow_right hm (by decide : 1 ≤ 2)
  unfold modulus
  nlinarith only [Nat.mul_le_mul h hq]

lemma mod_min (hq : 0 < q) (hm : 0 < m) : 32768 ≤ modulus q m :=
  (Nat.le_mul_of_pos_right _ hm).trans (lower_mod hq hm)
lemma mp (hq : 0 < q) (hm : 0 < m) : 0 < modulus q m :=
  lt_of_lt_of_le (by decide) (mod_min hq hm)

lemma band_mono (m : ℕ) : Monotone (band m) :=
  fun _ _ h => Nat.log_mono_right (Nat.div_le_div_right h)

lemma band_small (hm : 0 < m) (hi : m ≤ i) : m*8^(band m i) ≤ i := by
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hm).mp
    (Nat.pow_log_le_self 8 (Nat.div_pos hi hm).ne')

lemma band_big (hm : 0 < m) (i : ℕ) : i < m*8^(band m i+1) := by
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 8) _)

lemma wpos (m i : ℕ) : 0 < width m i := Nat.add_pos_left one_pos _
lemma wupper (m i : ℕ) : width m i ≤ 1+m := Nat.add_le_add_left (Nat.div_le_self _ _) _
lemma wmono (m : ℕ) : Antitone (width m) := by
  intro x y h
  exact Nat.add_le_add_left (Nat.div_le_div_left
    (Nat.pow_le_pow_right (by decide) (band_mono m h)) (by positivity)) _

lemma wdiv (m i : ℕ) : m < width m i*16^(band m i) := by
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 16^(band m i))).mp
  unfold width
  omega

lemma partial_count (hm : 0 < m) (i : ℕ) : i/width m i < 8*128^(band m i) := by
  apply (Nat.div_lt_iff_lt_mul (wpos _ _)).mpr
  apply (band_big hm i).trans_le
  apply (Nat.mul_le_mul_right _ (wdiv m i).le).trans
  have h : 128^(band m i) = 16^(band m i)*8^(band m i) := (mul_pow 16 8 _)
  rw [h,pow_succ]
  exact le_of_eq (by ring)

lemma digit_pos (hq : 0 < q) (m i : ℕ) : 0 < digit q m i := by
  unfold digit
  split_ifs
  · have := wpos m i
    positivity
  exact one_pos

lemma digit_upper (hq : 0 < q) (hm : 0 < m) (i : ℕ) : digit q m i < modulus q m := by
  have hh := mod_min hq hm
  unfold digit
  split_ifs
  · have h1 : width m i + i % width m i ≤ 4*m := by
      have := Nat.mod_lt i (wpos m i)
      have := wupper m i
      omega
    have h2 : m ≤ m^2 := by simpa using Nat.pow_le_pow_right hm (by decide : 1 ≤ 2)
    unfold modulus
    nlinarith only [Nat.mul_le_mul_left q h1,Nat.mul_le_mul_left q h2,Nat.mul_pos hq hm]
  omega

lemma first_antitone (h : i ≤ j) (hj : first q m j) : first q m i :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 8 h) hj

lemma digit_pair (hq : 0 < q) (h : i ≤ j) : digit q m j < 2*digit q m i := by
  by_cases hj : first q m j ∧ 1 < width m j
  · have hle := wmono m h
    have hi : first q m i ∧ 1 < width m i := ⟨first_antitone h hj.1,hj.2.trans_le hle⟩
    rw [digit,if_pos hj,digit,if_pos hi,mul_left_comm 2]
    apply Nat.mul_lt_mul_of_pos_left _ hq
    have := Nat.mod_lt j (wpos m j)
    omega
  rw [digit,if_neg hj]
  have := digit_pos hq m i
  omega

end AGrowth.Peak
end
end

/-! ## PeakColumns -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Peak

variable {q m N i j : ℕ}

lemma old_small (hq : 0 < q) (hm : 0 < m) : 2*q*m^2 < modulus q m := by
  unfold modulus
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 32768) hq)
    (by positivity)

lemma main_pos (hq : 0 < q) (hm : 0 < m) (N i : ℕ) : 0 < main q m N i := by
  unfold main
  split_ifs with hi
  · exact Nat.add_pos_left one_pos _
  unfold first at hi
  have := mp hq hm
  omega

lemma enter (hq : 0 < q) (hm : 0 < m) (N i : ℕ) : modulus q m ≤ entry q m N i :=
  (Nat.le_mul_of_pos_right _ (main_pos hq hm N i)).trans (Nat.le_add_right _ _)

lemma main_mono (hq : 0 < q) (hm : 0 < m) (hN : modulus q m ^ 2 ≤ N) :
    Monotone (main q m N) := by
  intro i j h
  have hp := mp hq hm
  have hle : modulus q m ≤ N/modulus q m := by
    rwa [Nat.le_div_iff_mul_le hp,← pow_two]
  by_cases hj : first q m j
  · rw [main,if_pos (first_antitone h hj),main,if_pos hj]
    apply Nat.add_le_add_left
    exact (Nat.div_le_div_right h).trans (Nat.div_le_div_left (wmono m h) (wpos m j))
  rw [main,main,if_neg hj]
  split_ifs with hi
  · unfold first at hi
    have := Nat.div_le_self i (width m i)
    omega
  omega

lemma digit_diff (hq : 0 < q) (hm : 0 < m) (hN : modulus q m ^ 2 ≤ N)
    (hi : m ≤ i) (h : i < j) (he : main q m N i = main q m N j) :
    ∃ k, 0 < k ∧ k ≤ m ∧ digit q m i + q*k = digit q m j := by
  have hp := mp hq hm
  have hj : first q m j := by
    by_contra hj
    rw [main,main,if_neg hj] at he
    split_ifs at he with hx
    · have hle : modulus q m ≤ N/modulus q m := by
        rwa [Nat.le_div_iff_mul_le hp,← pow_two]
      unfold first at hx
      have := Nat.div_le_self i (width m i)
      omega
    omega
  have hi' := first_antitone h.le hj
  rw [main,if_pos hi',main,if_pos hj] at he
  have hqeq : i/width m i = j/width m j := by omega
  have hg := wmono m h.le
  have hg' : 1 < width m j := by
    by_contra! hsmall
    have heq : width m j = 1 := by have := wpos m j; omega
    rw [heq,Nat.div_one] at hqeq
    have := Nat.div_le_self i (width m i)
    omega
  have ht : 0 < j/width m j := Nat.div_pos (by have := wupper m j; omega) (wpos _ _)
  have he' : width m i + i%width m i < width m j + j%width m j := by
    have h1 := Nat.mod_add_div i (width m i)
    have h2 := Nat.mod_add_div j (width m j)
    rw [hqeq] at h1
    have hx := Nat.mul_le_mul_right (j/width m j-1) hg
    rw [Nat.mul_sub, Nat.mul_sub] at hx
    have hsub := Nat.mul_le_mul_left (width m i) ht
    have hsub' := Nat.mul_le_mul_left (width m j) ht
    simp only [Nat.mul_one] at hx hsub hsub'
    omega
  have hu : width m j + j%width m j ≤ width m i + i%width m i + m := by
    have := Nat.mod_lt j (wpos m j)
    have := wupper m j
    omega
  refine ⟨width m j + j%width m j - (width m i + i%width m i),by omega,by omega,?_⟩
  rw [digit,if_pos ⟨hi',hg'.trans_le hg⟩,digit,if_pos ⟨hj,hg'⟩,← mul_add,
    Nat.add_sub_of_le he'.le]

lemma increases (hq : 0 < q) (hm : 0 < m) (hN : modulus q m ^ 2 ≤ N)
    (hi : m ≤ i) (h : i < j) : entry q m N i < entry q m N j := by
  rcases (main_mono hq hm hN h.le).eq_or_lt with he|he
  · obtain ⟨k,hk,_,hd⟩ := digit_diff hq hm hN hi h he
    unfold entry
    rw [he]
    exact Nat.add_lt_add_left (by have := Nat.mul_pos hq hk; omega) _
  have hle := Nat.mul_le_mul_left (modulus q m) he
  rw [Nat.mul_succ] at hle
  unfold entry
  exact (Nat.add_lt_add_left (digit_upper hq hm _) _).trans_le
    (hle.trans (Nat.le_add_right _ _))

lemma tail_lower (hq : 0 < q) (hm : 0 < m) (hN : modulus q m ^ 2 ≤ N)
    (hi : ¬first q m i) : 8*N ≤ entry q m N i := by
  have hp := mp hq hm
  have hle : modulus q m ≤ N/modulus q m := by
    rwa [Nat.le_div_iff_mul_le hp,← pow_two]
  have hdiv : N < (N/modulus q m+1)*modulus q m :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  unfold entry main
  rw [if_neg hi]
  have ht : 1 ≤ N/modulus q m := Nat.le_trans hp hle
  nlinarith only [hdiv,Nat.mul_le_mul_right (modulus q m) ht,
    Nat.zero_le (modulus q m*i),Nat.zero_le (digit q m i)]

lemma top (hq : 0 < q) (hm : 0 < m) (hN : modulus q m ^ 2 ≤ N) (hi : i < N) :
    entry q m N i ≤ 2*modulus q m*N := by
  have hD := mod_min hq hm
  have hD' := mp hq hm
  have hg : modulus q m ≤ N :=
    (show modulus q m ≤ modulus q m^2 by
      simpa using Nat.pow_le_pow_right hD' (by decide : 1 ≤ 2)).trans hN
  have hh := digit_upper hq hm i
  have hle := Nat.mul_le_mul_left (modulus q m) hi
  rw [Nat.mul_succ] at hle
  unfold entry main
  split_ifs with hx
  · nlinarith only [hh,hle,Nat.mul_le_mul_left (modulus q m) (Nat.div_le_self i (width m i)),
      Nat.mul_le_mul_left (modulus q m) (show 1 ≤ N by omega)]
  nlinarith only [hh,hle,Nat.div_mul_le_self N (modulus q m),Nat.mul_le_mul_right N hD,
    Nat.zero_le N]

end AGrowth.Peak
end
end

/-! ## PeakExponent -/
section
open Finset Filter
noncomputable section
namespace AGrowth

def rho : ℝ := 1 + Real.sqrt 2

lemma rho_lb : (7:ℝ)/3 < rho := by
  unfold rho
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
lemma rho_ub : rho < (5:ℝ)/2 := by
  unfold rho
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
lemma rho_pos : 0 < rho := by linarith [rho_lb]
lemma rho_gt : 2 < rho := by linarith [rho_lb]
lemma rho_quad : rho^2 = 2*rho+1 := by
  unfold rho
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

lemma rho_ident : 2+1/rho = rho := by
  rw [add_comm,← eq_sub_iff_add_eq,div_eq_iff rho_pos.ne']
  nlinarith only [rho_quad]

lemma rho_mono {p : ℝ} (h : rho ≤ p) : 2+1/p ≤ p := by
  calc
    _ ≤ 2+1/rho := add_le_add le_rfl (one_div_le_one_div_of_le rho_pos h)
    _ ≤ p := rho_ident.le.trans h

namespace Peak
variable {p : ℝ} {m q i D : ℕ}

def finish (p : ℝ) (D : ℕ) := ⌈(D:ℝ)^p⌉₊

lemma finish_min (hp : rho ≤ p) (hd : 0 < D) : D^2 ≤ finish p D := by
  have hh : (1:ℝ) ≤ D := by exact_mod_cast hd
  have he : (D:ℝ)^2 ≤ finish p D := by
    rw [← Real.rpow_natCast (D:ℝ) 2]
    exact (Real.rpow_le_rpow_of_exponent_le hh
      (by push_cast; exact rho_gt.le.trans hp)).trans (Nat.le_ceil _)
  exact_mod_cast he

lemma finish_upper (hp : rho ≤ p) (hd : 0 < D) : (finish p D:ℝ) ≤ 2*(D:ℝ)^p := by
  have h : (1:ℝ) ≤ (D:ℝ)^p :=
    Real.one_le_rpow (by exact_mod_cast hd) (rho_pos.le.trans hp)
  have hc := Nat.ceil_lt_add_one (zero_le_one.trans h)
  unfold finish
  linarith

lemma finish_root (hp : rho ≤ p) (D : ℕ) : (D:ℝ) ≤ (finish p D:ℝ)^(1/p) := by
  have hpos := rho_pos.trans_le hp
  have h := Real.rpow_le_rpow (show (0:ℝ) ≤ (D:ℝ)^p by positivity)
    (Nat.le_ceil _) (show 0 ≤ 1/p by positivity)
  rw [← Real.rpow_mul (by positivity),mul_one_div_cancel hpos.ne',Real.rpow_one] at h
  exact h

lemma mod_upper (hp : rho ≤ p) (hm : 0 < m) (hq : (q:ℝ) ≤ 2*(m:ℝ)^(1/p)) :
    (modulus q m:ℝ) ≤ 65536*(m:ℝ)^p := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold modulus
  push_cast
  calc
    _ ≤ 65536*((m:ℝ)^2*(m:ℝ)^(1/p)) := by
      linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (m:ℝ))]
    _ = 65536*(m:ℝ)^(2+1/p) := by
      rw [Real.rpow_add (by positivity),Real.rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm' (rho_mono hp))
      (by positivity)

lemma layer_power (hp : rho ≤ p) (j : ℕ) : (128:ℝ)^j ≤ ((8:ℝ)^j)^p := by
  have h1 : (128:ℝ)^j = ((8:ℝ)^j)^((7:ℝ)/3) := by
    rw [show (128:ℝ) = 2^7 by norm_num, show (8:ℝ) = 2^3 by norm_num,
      ← pow_mul,← pow_mul,← Real.rpow_natCast (2:ℝ) (3*j),
      ← Real.rpow_mul (by norm_num),← Real.rpow_natCast (2:ℝ) (7*j)]
    congr 1
    push_cast
    ring
  rw [h1]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    (rho_lb.le.trans hp)

def factor (p : ℝ) := 1000000+32*(8:ℝ)^p

lemma factor_pos (p : ℝ) : 0 < factor p := by unfold factor; positivity

lemma estimate (hp : rho ≤ p) (hq : 0 < q) (hm : 0 < m)
    (hq' : (q:ℝ) ≤ 2*(m:ℝ)^(1/p)) (hi : m ≤ i) :
    (entry q m (finish p (modulus q m)) i:ℝ) ≤ factor p*((i:ℝ)+1)^p := by
  let D := modulus q m
  let N := finish p D
  have hpp := rho_pos.trans_le hp
  have hd : 0 < D := mp hq hm
  have h : (entry q m N i:ℝ) ≤ (D:ℝ)*(main q m N i+1:ℝ) := by
    have hx : entry q m N i ≤ D*(main q m N i+1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (digit_upper hq hm _).le _
    exact_mod_cast hx
  apply h.trans
  by_cases hx : first q m i
  · have hc : main q m N i + 1 ≤ 10*128^(band m i) := by
      rw [main,if_pos hx]
      have ht := partial_count hm i
      have : 0 < 128^(band m i) := by positivity
      omega
    have hc' : (main q m N i:ℝ)+1 ≤ 10*(128:ℝ)^(band m i) := by exact_mod_cast hc
    have ht : (m:ℝ)*8^(band m i) ≤ (i:ℝ)+1 := by
      exact_mod_cast (band_small hm hi).trans (Nat.le_succ _)
    have hbase := Real.rpow_le_rpow (by positivity) ht hpp.le
    rw [Real.mul_rpow (by positivity) (by positivity)] at hbase
    have hh := hc'.trans (mul_le_mul_of_nonneg_left (layer_power hp _) (by norm_num))
    apply (mul_le_mul (mod_upper hp hm hq') hh (by positivity) (by positivity)).trans
    unfold factor
    linarith only [hbase,show 0 ≤ ((i:ℝ)+1)^p by positivity,
      show 0 ≤ (8:ℝ)^p*((i:ℝ)+1)^p by positivity]
  have hx' : (D:ℝ) ≤ 8*((i:ℝ)+1) := by
    change ¬ 8*i < D at hx
    exact_mod_cast (show D ≤ 8*(i+1) by omega)
  have hn : (D:ℝ)*(N/D:ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N D
  have hD := Real.rpow_le_rpow (Nat.cast_nonneg _) hx' hpp.le
  rw [Real.mul_rpow (by positivity) (by positivity)] at hD
  have hu : (N:ℝ) ≤ 2*(8:ℝ)^p*((i:ℝ)+1)^p := by
    linarith only [finish_upper hp hd,hD]
  have hi' : ((i:ℝ)+1)^2 ≤ ((i:ℝ)+1)^p := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (by simp) (rho_gt.le.trans hp)
  rw [main,if_neg hx]
  push_cast
  unfold factor
  change (D:ℝ)*(16*(↑(N/D:ℕ):ℝ)+i+1) ≤ _
  linarith only [hn,hu,hi',mul_le_mul_of_nonneg_right hx'
    (show 0 ≤ (i:ℝ)+1 by positivity),sq_nonneg ((i:ℝ)+1)]

end Peak
end AGrowth
end
end

/-! ## EdgePack -/
section
open Finset Filter
noncomputable section
namespace AGrowth

variable {p : ℝ} {a : ℕ → ℕ}

lemma ASeq.lower_step (ha : ASeq a) {n r : ℕ} (hn : 0 < n)
    (h : 0 < r → 4*a (r-1) ≤ n) : n*(r+1) ≤ 4*a (n-1) := by
  rcases eq_zero_or_pos r with h0 | h0
  · have := ha.index (n-1)
    rw [h0]
    omega
  have hu := h h0
  have hr : r ≤ a (r-1) := by simpa [Nat.sub_add_cancel h0] using ha.index (r-1)
  have hrel : n ≤ 2*(n-r-a (r-1)) := by omega
  have hc := ha.translate_bound r n
  have hx : r*(n-r-a (r-1)) ≤ a (n-1) := by rw [Nat.mul_sub]; omega
  nlinarith only [Nat.mul_le_mul_left r hrel,hx,
    Nat.mul_le_mul_left n (show r+1 ≤ 2*r by omega)]

/-- A uniform bound even at and beyond the critical power. -/
theorem packing_lower (ha : ASeq a) (hp : 1 ≤ p) (he : PowerCeiling a p) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : ℕ, ((i:ℝ)+1)^(1+1/p) ≤ B*(a i:ℝ) := by
  obtain ⟨K,hK,h⟩ := he
  let L := 1+4*K
  have hl : 1 ≤ L := by unfold L; linarith
  have hlp : 0 < L := zero_lt_one.trans_le hl
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hL : 4*K ≤ L^p := by
    exact (show 4*K ≤ L by unfold L; linarith).trans
      (by simpa using Real.rpow_le_rpow_of_exponent_le hl hp)
  refine ⟨4*L,by positivity,fun i => ?_⟩
  let x : ℝ := (i:ℝ)+1
  let r := ⌊x^(1/p)/L⌋₊
  have hx : 0 < x := by unfold x; positivity
  have hhi : x^(1/p) ≤ (r+1:ℝ)*L :=
    ((div_lt_iff₀ hlp).mp (Nat.lt_floor_add_one _)).le
  have hlo : (r:ℝ)*L ≤ x^(1/p) := (le_div_iff₀ hlp).mp (Nat.floor_le (by positivity))
  have h1 := Real.rpow_le_rpow (by positivity) hlo hp'.le
  rw [Real.mul_rpow (by positivity) hlp.le,← Real.rpow_mul hx.le,one_div_mul_cancel hp'.ne',
    Real.rpow_one] at h1
  have h2 : (↑(i+1:ℕ):ℝ)*(↑(r+1:ℕ):ℝ) ≤ 4*(a i:ℝ) := by
    have hi : 0 < r → 4*a (r-1) ≤ i+1 := by
      intro hr
      have he' := h (r-1)
      dsimp only at he'
      rw [show (↑(r-1:ℕ):ℝ)+1 = r by exact_mod_cast Nat.sub_add_cancel hr] at he'
      have h3 : 4*(a (r-1):ℝ) ≤ (i:ℝ)+1 := by
        change 4*(a (r-1):ℝ) ≤ x
        linarith only [h1,he',mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ (r:ℝ)^p by positivity)]
      exact_mod_cast h3
    exact_mod_cast ha.lower_step (Nat.succ_pos i) hi
  push_cast at h2
  change x^(1+1/p) ≤ _
  rw [Real.rpow_add hx,Real.rpow_one]
  change x*((r:ℝ)+1) ≤ _ at h2
  linarith only [mul_le_mul_of_nonneg_left hhi hx.le,mul_le_mul_of_nonneg_right h2 hlp.le]

end AGrowth
end
end

/-! ## EdgeBound -/
section
open Finset Filter
noncomputable section
namespace AGrowth

/-- This is b(n) = o(n^rho) with indices shifted by one. -/
def Subcritical (b : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ i : ℕ in atTop, C*b i ≤ ((i:ℝ)+1)^rho

def Low (a : ℕ → ℕ) := Subcritical (fun i => (a i:ℝ))

variable {a u : ℕ → ℕ} {b : ℕ → ℝ} {p : ℝ}

lemma eventually_rpow {p : ℝ} (hp : 0 < p) (C : ℝ) :
    ∀ᶠ i : ℕ in atTop, C ≤ ((i:ℝ)+1)^p := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((|C|+1)^(1/p))
  filter_upwards [eventually_ge_atTop N] with i hi
  have h : (|C|+1)^(1/p) ≤ (i:ℝ)+1 := hN.le.trans
    ((show (N:ℝ) ≤ i by exact_mod_cast hi).trans (by linarith))
  have h1 := Real.rpow_le_rpow (by positivity) h hp.le
  rw [←Real.rpow_mul (by positivity),one_div_mul_cancel hp.ne',Real.rpow_one] at h1
  linarith only [h1,le_abs_self C]

lemma subcritical_of_power (hp : p < rho) : Subcritical (fun i => ((i:ℝ)+1)^p) := by
  intro C _
  filter_upwards [eventually_rpow (sub_pos.mpr hp) C] with i hi
  exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ ((i:ℝ)+1)^p)).trans
    (le_of_eq (by rw [←Real.rpow_add (by positivity),sub_add_cancel]))

lemma Below.low (hg : Below a b) (hc : Subcritical b) : Low a := by
  obtain ⟨K,hK,h⟩ := hg
  intro C hC
  filter_upwards [hc (C*K) (by positivity)] with i hi
  exact (mul_le_mul_of_nonneg_left (h i) hC.le).trans (by rwa [← mul_assoc])

lemma Within.low (hw : Within u a) (ha : Low a) : Low u := by
  obtain ⟨L,hL,h⟩ := hw
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  intro C hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha (C*(L:ℝ)^rho) (by positivity))
  filter_upwards [eventually_ge_atTop N] with i hi
  have hm : i+1 ≤ L*(i+1) := Nat.le_mul_of_pos_left _ hL
  have hn := hN (L*(i+1)-1) (by omega)
  rw [show (↑(L*(i+1)-1:ℕ):ℝ)+1 = (L:ℝ)*(i+1:ℝ) by
       exact_mod_cast Nat.sub_add_cancel (show 1 ≤ L*(i+1) by omega),
    Real.mul_rpow hp.le (by positivity)] at hn
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp rho)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h i : (u i:ℝ) ≤ ↑(a (L*(i+1)-1))) hC.le)
    (by positivity : (0:ℝ) ≤ (L:ℝ)^rho)).trans (by linarith only [hn])

lemma Low.ceiling (ha : Low a) : PowerCeiling a rho := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ha 1 one_pos)
  let K := (range M).sup a
  refine ⟨(K:ℝ)+1,by positivity,fun i => ?_⟩
  have hi : 1 ≤ ((i:ℝ)+1)^rho := Real.one_le_rpow (by simp) rho_pos.le
  rcases lt_or_ge i M with h|h
  · have hx : (a i:ℝ) ≤ K := by exact_mod_cast (show a i ≤ K from le_sup (f:=a) (mem_range.mpr h))
    exact (hx.trans (by linarith : (K:ℝ) ≤ K+1)).trans (le_mul_of_one_le_right (by positivity) hi)
  have hh := hM i h
  simp only [one_mul] at hh
  exact hh.trans (le_mul_of_one_le_left (by positivity) (by simp))

lemma Low.square (ha : Low a) : ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n →
    a (n-1)^2 ≤ K*n^5 := by
  obtain ⟨L,hL,h⟩ := ha.ceiling
  obtain ⟨K,hK⟩ := exists_nat_gt (L^2)
  have hk : (0:ℝ) < K := lt_trans (by positivity) hK
  refine ⟨K,by exact_mod_cast hk, fun n hn => ?_⟩
  have h1 := h (n-1)
  dsimp only at h1
  rw [show (↑(n-1:ℕ):ℝ)+1 = n by exact_mod_cast Nat.sub_add_cancel hn] at h1
  have he : (a (n-1):ℝ)^2 ≤ (K:ℝ)*n^5 := by
    apply (pow_le_pow_left₀ (by positivity) h1 2).trans
    rw [mul_pow, ←Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
      ←Real.rpow_natCast (n:ℝ) 5]
    exact mul_le_mul hK.le (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn) (by push_cast; linarith [rho_ub])) (by positivity) hk.le
  exact_mod_cast he

end AGrowth
end
end

/-! ## EdgeWeights -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Blocks

variable {b D : ℕ → ℝ}

/-- Every path with finite total cost also passes all decreasing-weight tests.
No restriction on the growth of b occurs here. -/
theorem Plan.prices (p : Plan b)
    (hp : ∀ i, 0 < D i) (hm : Monotone D)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, b i ≤ K*((i:ℝ)+1)*D i) :
    Summable (fun i => 1 / D i) := by
  obtain ⟨C,hC,hc⟩ := p.height
  obtain ⟨K,hK,hk⟩ := h
  let L := grid (p.e 0)-1
  let s := p.normal
  let S := fun j => grid (p.e j)
  have sp (j : ℕ) : 0 < S j := gp _
  have step_bound (j : ℕ) : (s.N j:ℝ) * (1 / D (S j-1)) ≤ C*K*((S j:ℝ)/p.d j) := by
    have h1 := hk (S j-1)
    rw [show (↑(S j-1:ℕ):ℝ)+1 = S j by exact_mod_cast Nat.sub_add_cancel (sp j)] at h1
    have h2 : (s.N j:ℝ)*p.d j ≤ C*(K*S j*D (S j-1)) :=
      (hc j).trans (mul_le_mul_of_nonneg_left h1 hC.le)
    rw [mul_one_div,←mul_div_assoc,div_le_div_iff₀ (hp _) (by exact_mod_cast p.dp _)]
    exact h2.trans (le_of_eq (by ring))
  have ss : Summable (fun j => C*K*((S j:ℝ)/p.d j)) := p.left.mul_left _
  apply (summable_nat_add_iff L).mp
  apply summable_of_sum_le (fun n => (one_div_pos.mpr (hp (n+L))).le)
    (c := ∑' j, C*K*((S j:ℝ)/p.d j))
  intro v
  let t := fun n => s.stage (n+L)
  have hmem : ∀ n ∈ v, t n ∈ v.image t := fun _ hn => mem_image_of_mem _ hn
  rw [←sum_fiberwise_of_maps_to hmem]
  refine le_trans ?_ (ss.sum_le_tsum (v.image t) (fun _ _ => by positivity))
  apply sum_le_sum
  intro j _
  let P := v.filter (fun n => t n = j)
  have hsub : P ⊆ range (s.N j) := by
    intro n hn
    apply mem_range.mpr
    rw [← (mem_filter.mp hn).2]
    exact (Nat.le_add_right n L).trans_lt (s.inside _)
  have hle (n : ℕ) (hn : n ∈ P) : S j-1 ≤ n+L := by
    have ht : s.stage (n+L) = j := (mem_filter.mp hn).2
    cases j with
    | zero => exact Nat.le_add_left _ _
    | succ j => exact (Nat.sub_le _ _).trans (s.earlier (j := j) (by omega))
  have hsize : (P.card:ℝ) ≤ s.N j := by
    exact_mod_cast ((card_le_card hsub).trans (card_range _).le)
  calc
    _ ≤ ∑ _ ∈ P, 1 / D (S j-1) := sum_le_sum fun n hn =>
      one_div_le_one_div_of_le (hp _) (hm (hle n hn))
    _ = (P.card:ℝ) * (1 / D (S j-1)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (s.N j:ℝ) * (1 / D (S j-1)) :=
      mul_le_mul_of_nonneg_right hsize (one_div_pos.mpr (hp _)).le
    _ ≤ _ := step_bound j

lemma Plan.ratio (p : Plan b) (hb : ∀ i, 0 < b i)
    (hm : Monotone (fun i => b i / ((i:ℝ)+1))) :
    Summable (fun i : ℕ => ((i:ℝ)+1)/b i) := by
  have hs := p.prices (fun i => div_pos (hb i) (show (0:ℝ) < (i:ℝ)+1 by positivity)) hm
    ⟨1,one_pos,fun i => le_of_eq (by field_simp)⟩
  simpa [div_div_eq_mul_div] using hs

end AGrowth.Blocks
end
end

/-! ## PanelsCost -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Blocks

/-- At each cut remember the square of the last marked right endpoint, or zero. -/
def stored (e : ℕ → ℕ) (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => if f j then grid (e (j+1)) ^ 2 else stored e f j

def due (e : ℕ → ℕ) (f : ℕ → Bool) (j : ℕ) :=
  if f j then stored e f j else grid (e (j+1))

/-- Uses just a left and a right index, a memory state and one bit. -/
def toll (b : ℕ → ℝ) (u v m : ℕ) (z : Bool) :=
  (grid v:ℝ)*((grid u:ℝ) + (↑(if z then m else grid v : ℕ):ℝ))/b (grid u-1)

def cost (b : ℕ → ℝ) (e : ℕ → ℕ) (f : ℕ → Bool) (j : ℕ) :=
  toll b (e j) (e (j+1)) (stored e f j) (f j)

def Path (b : ℕ → ℝ) := ∃ (e : ℕ → ℕ) (f : ℕ → Bool),
  StrictMono e ∧ Summable (cost b e f)

variable {e : ℕ → ℕ} {f : ℕ → Bool} {b : ℕ → ℝ}

lemma cost_eq (b : ℕ → ℝ) (e : ℕ → ℕ) (f : ℕ → Bool) (j : ℕ) :
    cost b e f j = (grid (e (j+1)):ℝ)*((grid (e j):ℝ)+due e f j)/b (grid (e j)-1) := rfl

lemma toll_pos (hb : ∀ n, 0 < b n) (u v m : ℕ) (z : Bool) :
    0 < toll b u v m z := by
  have := gp u
  have := gp v
  have := hb (grid u-1)
  unfold toll
  positivity

lemma cost_pos (hb : ∀ n, 0 < b n) (e : ℕ → ℕ) (f : ℕ → Bool) (j : ℕ) :
    0 < cost b e f j := toll_pos hb _ _ _ _

lemma stored_le (he : StrictMono e) (f : ℕ → Bool) (j : ℕ) :
    stored e f j ≤ grid (e j)^2 := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [stored]
    split_ifs
    · exact le_rfl
    exact ih.trans (Nat.pow_le_pow_left (gm.monotone (he.monotone (Nat.le_succ j))) _)

lemma stored_grows (he : StrictMono e) (f : ℕ → Bool) : Monotone (stored e f) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [stored]
  split_ifs
  · exact (stored_le he f j).trans
      (Nat.pow_le_pow_left (gm.monotone (he.monotone (Nat.le_succ j))) _)
  exact le_rfl

lemma owed (he : StrictMono e) {i j : ℕ} (hi : f i = true) (hj : f j = true) (hij : i < j) :
    grid (e (i+1))^2 ≤ due e f j := by
  have hle := stored_grows he f hij
  change stored e f (i+1) ≤ stored e f j at hle
  rw [stored, if_pos hi] at hle
  rw [due,if_pos hj]
  exact hle

namespace Plan
variable (p : Plan b)

def flag (i : ℕ) : Bool := decide (p.d i < p.r i)

def credit : ℕ → ℝ
  | 0 => 0
  | i+1 => if p.flag i then (grid (p.e (i+1)):ℝ)/p.r i else credit i

lemma credit_pos (i : ℕ) : 0 ≤ p.credit i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [credit]
    split_ifs
    · positivity
    exact ih

lemma transfer {j k : ℕ} (h : j ≤ k) (hk : p.flag k = true) :
    (stored p.e p.flag j:ℝ)/p.d k ≤ p.credit j := by
  induction j with
  | zero => simp [stored,credit]
  | succ i ih =>
    rw [stored,credit]
    split_ifs with hi
    · have hd := p.dp k
      have hr := p.rp i
      rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_pow]
      have ht := p.spacing i k h (of_decide_eq_true hi) (of_decide_eq_true hk)
      have hx : grid (p.e (i+1))^2*p.r i ≤ grid (p.e (i+1))*p.d k := by
        rw [pow_two,mul_assoc]
        exact Nat.mul_le_mul_left _ ht
      exact_mod_cast hx
    exact ih (by omega)

lemma amortize (i : ℕ) :
    (due p.e p.flag i:ℝ)/p.d i + p.credit (i+1)
      ≤ (grid (p.e (i+1)):ℝ)/p.r i + p.credit i := by
  rw [due,credit]
  split_ifs with hi
  · rw [add_comm]
    exact add_le_add le_rfl (p.transfer le_rfl hi)
  apply add_le_add_left
  have hd : p.r i ≤ p.d i := le_of_not_gt (fun hh => hi (decide_eq_true hh))
  have hr := p.rp i
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hd)

lemma owed_summable :
    Summable (fun i => (due p.e p.flag i:ℝ)/p.d i) := by
  let v := fun i => (due p.e p.flag i:ℝ)/p.d i
  let w := fun i => (grid (p.e (i+1)):ℝ)/p.r i
  have hsum (n : ℕ) : (∑ i ∈ range n, v i) + p.credit n ≤ ∑ i ∈ range n, w i := by
    induction n with
    | zero => simp [credit]
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      have he : v n+p.credit (n+1) ≤ w n+p.credit n := p.amortize n
      linarith
  apply summable_of_sum_range_le (fun _ => by positivity) (c := ∑' i, w i)
  intro n
  apply le_trans (le_add_of_nonneg_right (p.credit_pos n))
  exact (hsum n).trans (p.right.sum_le_tsum _ (fun _ _ => by positivity))

theorem path (hb : ∀ i, 0 < b i) (p : Plan b) : Path b := by
  obtain ⟨C,hC,hc⟩ := p.height
  refine ⟨p.e,p.flag,p.inc,Summable.of_nonneg_of_le
    (fun i => (cost_pos hb _ _ i).le) ?_ ((p.left.add p.owed_summable).mul_left C)⟩
  intro i
  rw [cost_eq]
  change _ ≤ C*((grid (p.e i):ℝ)/p.d i + (due p.e p.flag i:ℝ)/p.d i)
  have hd := p.dp i
  rw [← add_div,← mul_div_assoc,div_le_div_iff₀ (hb _) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (hc i)
    (show 0 ≤ (grid (p.e i):ℝ)+due p.e p.flag i by positivity)]

end Plan
end AGrowth.Blocks
end
end

/-! ## PanelsSelect -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Blocks

namespace Reserve

variable {e d : ℕ → ℕ} {f : ℕ → Bool}

def fits (e d : ℕ → ℕ) (f : ℕ → Bool) (i r : ℕ) :=
  0 < r ∧ (grid (e (i+1))^2 ≤ r ∨
    (f i = false ∧ d i ≤ r) ∨
    (f i = true ∧ ∃ j, i < j ∧ f j = true ∧ d j < 2*grid (e (i+1))*r))

lemma fits_self (i : ℕ) : ∃ r, fits e d f i r :=
  ⟨_,pow_pos (gp _) _,Or.inl le_rfl⟩

open Classical in
def cap (e d : ℕ → ℕ) (f : ℕ → Bool) (i : ℕ) := Nat.find (fits_self (e := e) (d := d) (f := f) i)

lemma spec (i : ℕ) : fits e d f i (cap e d f i) := by
  classical
  exact Nat.find_spec (fits_self _)

lemma min_cap {i r : ℕ} (h : fits e d f i r) : cap e d f i ≤ r := by
  classical
  exact Nat.find_min' (fits_self i) h

lemma active (hd : ∀ i, 0 < d i) {i : ℕ} (hi : d i < cap e d f i) : f i = true := by
  by_contra! hx
  have hf : f i = false := by simpa using hx
  exact hi.not_ge (min_cap ⟨hd _,Or.inr (Or.inl ⟨hf,le_rfl⟩)⟩)

lemma separated (hd : ∀ i, 0 < d i) {i j : ℕ} (hij : i < j)
    (hi : d i < cap e d f i) (hj : d j < cap e d f j) :
    grid (e (i+1))*cap e d f i ≤ d j := by
  let r := cap e d f i
  have h2 : 2 ≤ r := Nat.le_trans (Nat.succ_le_succ (hd i)) hi
  have hle : 2*grid (e (i+1))*(r-1) ≤ d j := by
    by_contra! h
    have hc : cap e d f i ≤ r-1 :=
      min_cap ⟨by omega,Or.inr (Or.inr ⟨active hd hi,j,hij,active hd hj,h⟩)⟩
    change r ≤ r-1 at hc
    omega
  exact le_trans (by
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (show r ≤ 2*(r-1) by omega)) hle

lemma squares_bound {i j : ℕ} (he : StrictMono e)
    (hi : f i = true) (hj : f j = true) (hij : i < j) :
    grid (2*e (i+1)) ≤ due e f j := by
  have ht : grid (2*e (i+1)) = grid (e (i+1))^2 := by
    rw [two_mul,combine,pow_two]
  rw [ht]
  exact owed he hi hj hij

lemma summable_inv : Summable (fun j => (1:ℝ)/grid j) := by
  have h : Summable (fun j : ℕ => (1/128:ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa only [grid,div_pow,one_pow,Nat.cast_pow,Nat.cast_ofNat] using h

lemma pay (he : StrictMono e) (hd : ∀ i, 0 < d i)
    (hf : Summable (fun i => (due e f i:ℝ)/d i)) :
    Summable (fun i => (grid (e (i+1)):ℝ)/cap e d f i) := by
  have hei : Function.Injective (fun i => e (i+1)) :=
    fun _ _ h => Nat.succ.inj (he.injective h)
  have g := (summable_inv.comp_injective hei).add hf
  have hpow : Function.Injective (fun i => 2*e (i+1)) := by
    intro i j h
    exact hei (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)
  apply charge (b := fun u => 2/(d u:ℝ)) hpow (fun _ => by positivity)
    (fun _ => by simp only [Function.comp_apply]; positivity)
    (fun _ => by positivity) (fun _ => by positivity) g (hf.mul_left 2)
  intro i
  have hr := (spec (e := e) (d := d) (f := f) i).1
  have hp := gp (e (i+1))
  rcases (spec (e := e) (d := d) (f := f) i).2 with hx|⟨hi,hx⟩|⟨hi,j,hij,hj,hx⟩
  · left
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    change _ ≤ (1:ℝ)/grid (e (i+1))
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_two]
    exact_mod_cast hx
  · left
    change _ ≤ (1:ℝ)/grid (e (i+1)) + (due e f i:ℝ)/d i
    apply le_add_of_nonneg_of_le (by positivity)
    rw [due,if_neg (by simp [hi])]
    have := hd i
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hx)
  right
  refine ⟨j,?_,?_⟩
  · have := hd j
    rw [two_mul,combine,Nat.cast_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have ht : (d j:ℝ) ≤ 2*grid (e (i+1))*cap e d f i := by exact_mod_cast hx.le
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (grid (e (i+1))))]
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : (grid (2*e (i+1)):ℝ) ≤ due e f j := by exact_mod_cast squares_bound he hi hj hij
  linarith

end Reserve
end AGrowth.Blocks
end
end

/-! ## PanelsPath -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Blocks

variable {e : ℕ → ℕ} {f : ℕ → Bool} {b : ℕ → ℝ}

lemma round_height (hb : ∀ i, 0 < b i) (hs : Summable (cost b e f)) :
    ∃ d : ℕ → ℕ, (∀ i, 0 < d i) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ j, (grid (e (j+1)):ℝ)*d j ≤ C*b (grid (e j)-1)) ∧
    Summable (fun j => (grid (e j):ℝ)/d j) ∧ Summable (fun j => (due e f j:ℝ)/d j) := by
  let d := fun j => ⌈b (grid (e j)-1)/(grid (e (j+1)):ℝ)⌉₊
  have hdp (j : ℕ) : 0 < d j := Nat.ceil_pos.mpr (div_pos (hb _) (by exact_mod_cast gp _))
  let C := ∑' j, cost b e f j
  have hC : 0 ≤ C := tsum_nonneg (fun _ => (cost_pos hb _ _ _).le)
  have hhi (j : ℕ) : (grid (e (j+1)):ℝ) * d j ≤ (1+C)*b (grid (e j)-1) := by
    have hx : cost b e f j ≤ C := hs.le_tsum _ (fun _ _ => (cost_pos hb _ _ _).le)
    rw [cost_eq,div_le_iff₀ (hb _)] at hx
    have hp : (0:ℝ) < grid (e (j+1)) := by exact_mod_cast gp _
    have hs' : (1:ℝ) ≤ grid (e j) := by exact_mod_cast gp _
    have hn : (grid (e (j+1)):ℝ) ≤ C*b (grid (e j)-1) := by
      apply le_trans _ hx
      exact le_mul_of_one_le_right hp.le (hs'.trans (le_add_of_nonneg_right (by positivity)))
    have hd : (d j:ℝ) < b (grid (e j)-1)/grid (e (j+1)) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (hb _).le hp.le)
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ hp] at hd
    linarith only [hd,hn]
  have hall : Summable (fun j => ((grid (e j):ℝ)+due e f j)/d j) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hs
    intro j
    have hp : (0:ℝ) < grid (e (j+1)) := by exact_mod_cast gp _
    have hd := hdp j
    have hle : b (grid (e j)-1) ≤ (d j:ℝ)*grid (e (j+1)) :=
      (div_le_iff₀ hp).mp (Nat.le_ceil _)
    rw [cost_eq,div_le_div_iff₀ (by positivity) (hb _)]
    linarith only [mul_le_mul_of_nonneg_left hle
      (show 0 ≤ (grid (e j):ℝ)+due e f j by positivity)]
  refine ⟨d,hdp,⟨1+C,by positivity,hhi⟩,?_,?_⟩
  · apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hall
    intro j
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hall
  intro j
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem path_iff (hb : ∀ i, 0 < b i) : Path b ↔ Nonempty (Plan b) := by
  constructor
  · rintro ⟨e,f,he,hs⟩
    obtain ⟨d,hd,hbound,hl,hr⟩ := round_height hb hs
    exact ⟨⟨e,d,Reserve.cap e d f,he,hd,fun i => (Reserve.spec i).1,hbound,
      hl,Reserve.pay he hd hr,fun _ _ => Reserve.separated hd⟩⟩
  exact fun h => Plan.path hb h.some

end AGrowth.Blocks
end
end

/-! ## PanelsFinitary -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks
variable {e : ℕ → ℕ} {f : ℕ → Bool} {b : ℕ → ℝ}

def update (m v : ℕ) (z : Bool) := if z then grid v ^ 2 else m

/-- An exact finite test. Starting from u, the next exponent v ranges only from u+1 to H.
An edge consumes its toll and updates the memory m. -/
inductive Reach (b : ℕ → ℝ) (H : ℕ) : ℕ → ℕ → ℝ → Prop where
  | stop {u m : ℕ} {c : ℝ} (hu : H ≤ u) (hc : 0 ≤ c) : Reach b H u m c
  | move {u v m : ℕ} {c : ℝ} (z : Bool) (hu : u < v) (hv : v ≤ H)
      (h : Reach b H v (update m v z) (c - toll b u v m z)) : Reach b H u m c

def Bounded (b : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ H, Reach b H 0 0 C

lemma Reach.nonneg (hb : ∀ i, 0 < b i) {H u m : ℕ} {c : ℝ} (h : Reach b H u m c) :
    0 ≤ c := by
  induction h with
  | stop _ hc => exact hc
  | @move u v m c z _ _ _ ih =>
    exact (toll_pos hb u v m z).le.trans (sub_nonneg.mp ih)

lemma toll_mono (hb : ∀ i, 0 < b i) (u m : ℕ) (z : Bool) :
    Monotone (fun v => toll b u v m z) := by
  intro x y h
  have hg : (grid x:ℝ) ≤ grid y := by exact_mod_cast gm.monotone h
  apply div_le_div_of_nonneg_right _ (hb _).le
  apply mul_le_mul hg _ (by positivity) (by positivity)
  split_ifs
  · exact le_rfl
  exact add_le_add le_rfl hg

lemma path_reach (hb : ∀ i, 0 < b i) (he : StrictMono e) (hs : Summable (cost b e f))
    (H i : ℕ) (c : ℝ)
    (hc : ∑' k, cost b e f k ≤ c + ∑ k ∈ range i, cost b e f k) :
    Reach b H (e i) (stored e f i) c := by
  have hle (j : ℕ) := hs.sum_le_tsum (range j) (fun k _ => (cost_pos hb e f k).le)
  rcases le_or_gt H (e i) with h|h
  · exact .stop h (by linarith only [hle i,hc])
  have hs' := hle (i+1)
  rw [sum_range_succ] at hs'
  have he' : e i < e (i+1) := he (Nat.lt_succ_self i)
  rcases le_or_gt H (e (i+1)) with hx|hx
  · refine .move (f i) h le_rfl (.stop le_rfl ?_)
    have hpay : toll b (e i) H (stored e f i) (f i) ≤ cost b e f i :=
      toll_mono hb _ _ _ hx
    linarith only [hc,hs',hpay]
  apply Reach.move (f i) he' hx.le
  have hr := path_reach hb he hs H (i+1) (c-cost b e f i)
    (by rw [sum_range_succ]; linarith only [hc])
  rw [stored] at hr
  exact hr
termination_by H - e i
decreasing_by omega

theorem finite_of_path (hb : ∀ i, 0 < b i) (h : Path b) : Bounded b := by
  obtain ⟨e,f,he,hs⟩ := h
  let t := ∑' k, cost b e f k
  have ht : 0 ≤ t := tsum_nonneg (fun k => (cost_pos hb e f k).le)
  rcases Nat.eq_zero_or_pos (e 0) with hz|hz
  · refine ⟨t,fun H => ?_⟩
    have hu := path_reach hb he hs H 0 t (by simp [t])
    rwa [hz,stored] at hu
  refine ⟨t+toll b 0 (e 0) 0 false,fun H => ?_⟩
  rcases le_or_gt (e 0) H with heH|heH
  · apply Reach.move false hz heH
    rw [add_sub_cancel_right]
    exact path_reach hb he hs H 0 t (by simp [t])
  rcases Nat.eq_zero_or_pos H with h|h
  · exact .stop h.le (add_nonneg ht (toll_pos hb _ _ _ _).le)
  refine .move false h le_rfl (.stop le_rfl (sub_nonneg.mpr ?_))
  exact (toll_mono hb 0 0 false heH.le).trans (le_add_of_nonneg_left ht)

structure Live (b : ℕ → ℝ) where
  u : ℕ
  m : ℕ
  c : ℝ
  more : ∃ᶠ H : ℕ in atTop, Reach b H u m c

lemma Live.pos (hb : ∀ i, 0 < b i) (s : Live b) : 0 ≤ s.c := by
  obtain ⟨_,h⟩ := s.more.exists
  exact h.nonneg hb

lemma first_move (hb : ∀ i, 0 < b i) (s : Live b) :
    ∃ z : Bool, ∃ r : Live b, s.u < r.u ∧ r.m = update s.m r.u z ∧
      r.c = s.c - toll b s.u r.u s.m z := by
  obtain ⟨M,hM⟩ := exists_nat_gt (s.c*b (grid s.u-1))
  have hv : ∃ᶠ H : ℕ in atTop, ∃ v ∈ range M, ∃ z : Bool, s.u < v ∧
      Reach b H v (update s.m v z) (s.c - toll b s.u v s.m z) := by
    apply (s.more.and_eventually (eventually_gt_atTop s.u)).mono
    intro H h
    obtain ⟨h,hH⟩ := h
    cases h with
    | stop h _ => exact (hH.not_ge h).elim
    | @move _ v _ _ z hu _ h =>
      refine ⟨v,mem_range.mpr ?_,z,hu,h⟩
      have hx := sub_nonneg.mp (h.nonneg hb)
      rw [toll,div_le_iff₀ (hb _)] at hx
      have hle : (1:ℝ) ≤ (grid s.u:ℝ)+(↑(if z then s.m else grid v : ℕ):ℝ) :=
        le_trans (by exact_mod_cast gp _) (le_add_of_nonneg_right (by positivity))
      have hv' := lt_of_le_of_lt (le_mul_of_one_le_right
        (Nat.cast_nonneg (α := ℝ) (grid v)) hle) (hx.trans_lt hM)
      exact lt_of_le_of_lt (gm.id_le v) (by exact_mod_cast hv')
  obtain ⟨v,_,hv'⟩ := (frequently_exists_finset _).mp hv
  obtain ⟨z,hz⟩ := frequently_exists.mp hv'
  obtain ⟨_,hu,_⟩ := hz.exists
  exact ⟨z,⟨v,update s.m v z,s.c-toll b s.u v s.m z,hz.mono (fun _ h => h.2)⟩,hu,rfl,rfl⟩

theorem path_of_finite (hb : ∀ i, 0 < b i) (h : Bounded b) : Path b := by
  obtain ⟨C,hC⟩ := h
  let initial : Live b := ⟨0,0,C,(Eventually.of_forall hC).frequently⟩
  choose z step hstep using first_move hb
  let run : ℕ → Live b := Nat.rec initial (fun _ r => step r)
  let e := fun i => (run i).u
  let f := fun i => z (run i)
  have he : StrictMono e := strictMono_nat_of_lt_succ (fun i => (hstep (run i)).1)
  have hm (i : ℕ) : stored e f i = (run i).m := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [stored,ih]
      exact (hstep (run i)).2.1.symm
  have hp (i : ℕ) : (run (i+1)).c = (run i).c - cost b e f i := by
    rw [cost,hm]
    exact (hstep (run i)).2.2
  have hsum (n : ℕ) : (∑ i ∈ range n, cost b e f i) + (run n).c = C := by
    induction n with
    | zero => rw [sum_range_zero, zero_add]; rfl
    | succ i ih => rw [sum_range_succ,hp]; linarith
  refine ⟨e,f,he,summable_of_sum_range_le (c := C) (fun i => (cost_pos hb e f i).le) ?_⟩
  intro n
  exact (le_add_of_nonneg_right (Live.pos hb (run n))).trans (hsum n).le

theorem finite_iff (hb : ∀ i, 0 < b i) : Path b ↔ Bounded b :=
  ⟨finite_of_path hb,path_of_finite hb⟩

end AGrowth.Blocks
end
end

/-! ## PanelsOpt -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Blocks

variable {H u v m : ℕ} {c : ℝ} {b : ℕ → ℝ}

def moves (H u : ℕ) := (Ioc u H) ×ˢ (univ : Finset Bool)

lemma moves_nonempty (h : u < H) : (moves H u).Nonempty :=
  ⟨(H,false),mem_product.mpr ⟨mem_Ioc.mpr ⟨h,le_rfl⟩,mem_univ _⟩⟩

/-- Bellman recursion. At least H-u rounds suffice. -/
def dp (b : ℕ → ℝ) (H : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | n+1, u, m => if h : u < H then
      (moves H u).inf' (moves_nonempty h) (fun p =>
        toll b u p.1 m p.2 + dp b H n p.1 (update m p.1 p.2))
    else 0

lemma dp_stop (h : H ≤ u) (n m : ℕ) : dp b H n u m = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [dp,dif_neg h.not_gt]

lemma dp_step (hu : u < v) (hv : v ≤ H) (n m : ℕ) (z : Bool) :
    dp b H (n+1) u m ≤ toll b u v m z + dp b H n v (update m v z) := by
  rw [dp,dif_pos (hu.trans_le hv)]
  have hh : (v,z) ∈ moves H u := mem_product.mpr ⟨mem_Ioc.mpr ⟨hu,hv⟩,mem_univ _⟩
  exact inf'_le _ hh

lemma dp_best (h : u < H) (n m : ℕ) : ∃ v z, u < v ∧ v ≤ H ∧
    dp b H (n+1) u m = toll b u v m z + dp b H n v (update m v z) := by
  rw [dp,dif_pos h]
  obtain ⟨⟨v,z⟩,hv,he⟩ := exists_mem_eq_inf' (moves_nonempty h)
    (fun p => toll b u p.1 m p.2 + dp b H n p.1 (update m p.1 p.2))
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_product.mp hv).1
  exact ⟨v,z,h1,h2,he⟩

theorem dp_iff (n : ℕ) (hr : H ≤ u+n) : dp b H n u m ≤ c ↔ Reach b H u m c := by
  induction n generalizing u m c with
  | zero =>
    rw [Nat.add_zero] at hr
    rw [dp_stop hr]
    refine ⟨fun hc => .stop hr hc,fun h => ?_⟩
    cases h with
    | stop _ hc => exact hc
    | move _ h1 h2 _ => omega
  | succ n ih =>
    constructor
    · intro h
      rcases le_or_gt H u with hs|hs
      · rw [dp_stop hs] at h
        exact .stop hs h
      obtain ⟨v,z,h1,h2,he⟩ := dp_best (b := b) hs n m
      refine .move z h1 h2 ((ih (u := v) (by omega)).mp ?_)
      rw [he] at h
      linarith
    intro h
    cases h with
    | stop hs hc => rw [dp_stop hs]; exact hc
    | @move _ v _ _ z hu hv hrest =>
      have hn := (ih (u := v) (by omega)).mpr hrest
      exact (dp_step hu hv n m z).trans (by linarith)

def value (b : ℕ → ℝ) (H : ℕ) := dp b H H 0 0

theorem value_iff : (∃ C : ℝ, ∀ H, value b H ≤ C) ↔ Bounded b := by
  unfold Bounded value
  exact exists_congr (fun _ => forall_congr' (fun H => dp_iff H (by omega)))

end AGrowth.Blocks
end
end

/-! ## PanelsError -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

variable {θ : ℝ} {N T q : ℕ} {p : ℤ} {a : ℕ → ℕ}

lemma phase_multiple (h : 8*((N:ℝ)*T)*|θ*q-p| ≤ 1) (hq : 0 < q)
    {k : ℕ} (hk : q*k ≤ N*T) :
    phase θ (q*k) = k * |θ*q-p| := by
  have hle : (k:ℝ) ≤ (N:ℝ)*T := by
    exact_mod_cast (Nat.le_mul_of_pos_left k hq).trans hk
  have hid : θ*(q*k:ℕ) - ((p*(k:ℤ):ℤ):ℝ) = (k:ℝ)*(θ*q-p) := by push_cast; ring
  have he : |θ*(q*k:ℕ) - ((p*(k:ℤ):ℤ):ℝ)| = (k:ℝ)*|θ*q-p| := by
    rw [hid,abs_mul,Nat.abs_cast]
  have ht : |θ*(q*k:ℕ) - ((p*(k:ℤ):ℤ):ℝ)| < 1/2 := by
    linarith only [he,h,mul_le_mul_of_nonneg_right hle (abs_nonneg (θ*q-p))]
  have hr : round (θ*(q*k:ℕ)) = p*k := by
    rw [round_eq_iff,Set.mem_Ico]
    obtain ⟨h1,h2⟩ := abs_lt.mp ht
    constructor <;> linarith
  unfold phase err
  rwa [hr]

lemma bill_covers {Y : Finset ℕ} (ha : StrictMono a)
    (hs : Y ⊆ divisibleBlock a q N) :
    ∑ x ∈ Y, phase θ x ≤ bill a θ N := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => phase_nonneg _ _))
  unfold divisibleBlock bill
  rw [sum_image ha.injective.injOn]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => phase_nonneg _ _)

lemma phase_paid (hn : 16 ≤ N) (ha : StrictMono a) (hq : 0 < q)
    (he : 8*((N:ℝ)*T)*|θ*q-p| ≤ 1) (hb : ∀ i < N, a i ≤ N*T)
    (hy : N ≤ 4*(divisibleBlock a q N).card) :
    (N:ℝ)^2*|θ*q-p| ≤ 128*bill a θ N := by
  classical
  let X := divisibleBlock a q N
  let M := (N+7)/8
  let Y := X \ (range M).image (q*·)
  have hcard : N ≤ 16*Y.card := by
    have h : X.card ≤ Y.card + ((range M).image (q*·)).card := card_le_card_sdiff_add_card
    have h' : ((range M).image (q*·)).card ≤ M := card_image_le.trans (card_range M).le
    change N ≤ 4*X.card at hy
    have hmx : 8*M ≤ N+7 := by unfold M; omega
    omega
  have hmin (x : ℕ) (hx : x ∈ Y) : (M:ℝ)*|θ*q-p| ≤ phase θ x := by
    obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
    have hh := (divisibleBlock_prop ha hx1).2.1
    obtain ⟨l,rfl⟩ := hh.1
    have hml : M ≤ l := le_of_not_gt (fun hlt =>
      hx2 (mem_image.mpr ⟨l,mem_range.mpr hlt,rfl⟩))
    rw [phase_multiple he hq (hh.2.trans (hb (N-1) (by omega)))]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hml) (abs_nonneg _)
  have ht : (Y.card:ℝ)*((M:ℝ)*|θ*q-p|) ≤ bill a θ N := by
    have hy' : Y ⊆ divisibleBlock a q N := sdiff_subset
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hmin).trans (bill_covers ha hy')
  have hle : (N:ℝ)^2 ≤ 128*((Y.card:ℝ)*M) := by
    have hl : N ≤ 8*M := by unfold M; omega
    exact_mod_cast (show N^2 ≤ 128*(Y.card*M) by nlinarith only [Nat.mul_le_mul hcard hl])
  linarith only [mul_le_mul_of_nonneg_right hle (abs_nonneg (θ*q-p)),ht]

/-- An allowance with enough room to connect to any different later denominator. -/
lemma allowance (hn : 16 ≤ N) (ht : 128 ≤ T) (hi : Aperiodic θ)
    (ha : StrictMono a) (hb : ∀ i < N, a i ≤ N*T)
    (hc : 4000*(T:ℝ)*bill a θ N < N) (hf : Fits θ N T q) :
    ∃ r : ℕ, 0 < r ∧ (↑(128*N:ℕ):ℝ)/r ≤ 2^24*bill a θ N ∧
    ∃ p : ℤ, Best θ q p ∧ 8*((N:ℝ)*T)*|θ*q-p| ≤ 1 ∧
      4*(↑(128*N*r:ℕ):ℝ)*|θ*q-p| ≤ 1 := by
  have hq : q ≤ 8*T := by obtain ⟨_,_,h,_⟩ := hf; exact h
  have hy : N ≤ 4*(divisibleBlock a q N).card := by
    apply hf.abundant ha hb le_rfl
    have hq' : 8*(q:ℝ) ≤ 4000*T := by exact_mod_cast (by omega : 8*q ≤ 4000*T)
    exact (mul_le_mul_of_nonneg_right hq' (bill_nonneg _ _ _)).trans_lt hc
  obtain ⟨p,hp,_,he⟩ := hf
  have hpaid := phase_paid hn ha hp.1 he hb hy
  let δ := |θ*q-p|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (hi q hp.1 p))
  let x := 1/(512*(N:ℝ)*δ)
  have hx : 1 ≤ x := by
    rw [show x = _ from (rfl : x = 1/(512*(N:ℝ)*δ)),le_div_iff₀ (by positivity)]
    have ht' : (128:ℝ) ≤ T := by exact_mod_cast ht
    change 8*((N:ℝ)*T)*δ ≤ 1 at he
    linarith only [he,mul_le_mul_of_nonneg_right ht'
      (show 0 ≤ (N:ℝ)*δ by positivity),show 0 ≤ (N:ℝ)*δ by positivity]
  let r := ⌊x⌋₊
  have hr : 0 < r := Nat.floor_pos.mpr hx
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨r,hr,?_,p,hp,he,?_⟩
  · have hlo : 1 ≤ (2*r:ℝ)*(512*N*δ) := by
      apply (div_le_iff₀ (by positivity : 0 < 512*(N:ℝ)*δ)).mp
      change x ≤ _
      linarith only [hr',show x < (r:ℝ)+1 from Nat.lt_floor_add_one _]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < r)).mpr
    change (N:ℝ)^2*δ ≤ 128*bill a θ N at hpaid
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hpaid (Nat.cast_nonneg (α := ℝ) r)]
  have hle : (r:ℝ)*(512*N*δ) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 512*(N:ℝ)*δ)).mp (Nat.floor_le (zero_le_one.trans hx))
  change 4*(↑(128*N*r:ℕ):ℝ)*δ ≤ 1
  push_cast
  linarith only [hle]

end AGrowth.Blocks
end
end

/-! ## PanelsSignal -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

variable {a : ℕ → ℕ} {θ : ℝ}

/-- A block whose ordinary cost was not covered by the phase sum. -/
structure Event (a : ℕ → ℕ) (θ : ℝ) (n T q h r : ℕ) : Prop where
  large : 16 ≤ n
  size : n < q^2
  short : q ≤ 8*T
  area : q*n ≤ 16*a (n-1)
  rp : 0 < r
  paid : (↑(128*n:ℕ):ℝ)/r ≤ 2^24*bill a θ n
  phase : ∃ p : ℤ, Best θ q p ∧ 8*((n:ℝ)*T)*|θ*q-p| ≤ 1 ∧
      4*(↑(128*n*r:ℕ):ℝ)*|θ*q-p| ≤ 1
  early : 2*2^h ≤ n
  threshold : q*n < 64*a (2*2^h-1)
  left : (↑(2^h:ℕ):ℝ) ≤ 8*(q:ℝ)*bill a θ (2^h)

structure Signals (a : ℕ → ℕ) (θ : ℝ) where
  T : ℕ → ℕ
  q : ℕ → ℕ
  h : ℕ → ℕ
  r : ℕ → ℕ
  tp : ∀ j, 0 < T j
  width : ∀ j, grid j*T j ≤ 2*a (grid j-1)
  cover : ∀ j, a (grid j-1) ≤ grid j*T j
  event : ∀ j, 0 < q j → Event a θ (grid j) (T j) (q j) (h j) (r j)
  regular : Summable (fun j => if q j = 0 then (grid j:ℝ)/T j else 0)

end AGrowth.Blocks
end
end

/-! ## PanelsOrder -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks.Signals

variable {a : ℕ → ℕ} {θ : ℝ} (s : Signals a θ)

def start (j : ℕ) := min j (low (2*2^s.h j)+1)
lemma start_le (j : ℕ) : s.start j ≤ j := min_le_left _ _

lemma left_endpoint {j : ℕ} (h : 0 < s.q j) : 2*2^s.h j ≤ grid (s.start j) := by
  unfold start
  rcases le_total j (low (2*2^s.h j)+1) with hle | hle
  · rw [min_eq_left hle]
    exact (s.event j h).early
  rw [min_eq_right hle,step]
  exact (low_gt _).le

lemma endpoint_small (j : ℕ) : grid (s.start j) ≤ 256*2^s.h j := by
  apply (gm.monotone (show s.start j ≤ low (2*2^s.h j)+1 from min_le_right _ _)).trans
  rw [step]
  have h1 : grid (low (2*2^s.h j)) ≤ 2*2^s.h j := low_ge (by positivity)
  omega

lemma divide (ha : StrictMono a) {i j : ℕ} (hij : i < j)
    (hi : 0 < s.q i) (hj : 0 < s.q j) (hne : s.q j ≠ s.q i) :
    128*grid i*s.r i ≤ s.q j ∧ 4*a (grid i-1) ≤ s.q j := by
  have ei := s.event _ hi
  have ej := s.event _ hj
  obtain ⟨p,hp,h1,h2⟩ := ei.phase
  obtain ⟨p',hp',h3,_⟩ := ej.phase
  have hqa : s.q i ≤ a (grid i-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16)
    rw [mul_comm 16 (s.q i)]
    exact (Nat.mul_le_mul_left _ ei.large).trans ei.area
  have hw : s.q i ≤ grid j*s.T j :=
    hqa.trans ((ha.monotone (Nat.sub_le_sub_right (gm hij).le 1)).trans (s.cover j))
  have hx : 8*(s.q i:ℝ)*|θ*s.q j-p'| ≤ 1 := by
    have hw' : (s.q i:ℝ) ≤ (grid j:ℝ)*s.T j := by exact_mod_cast hw
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by norm_num))
      (abs_nonneg _)).trans h3
  have lower : 1 ≤ 2*(s.q j:ℝ)*|θ*s.q i-p| := by
    by_contra! hlt
    have hcross : (s.q i:ℤ)*p' = (s.q j:ℤ)*p := cross_of_small (θ := θ) (by linarith)
    exact hne (le_antisymm (hp'.le_of_cross hi _ hcross.symm) (hp.le_of_cross hj _ hcross))
  have cmp {x : ℕ} (h : 2*(x:ℝ)*|θ*s.q i-p| ≤ 1) : x ≤ s.q j := by
    have hp0 : 0 < |θ*s.q i-p| := pos_of_mul_pos_right (zero_lt_one.trans_le lower)
      (by positivity)
    have hl : (x:ℝ) ≤ s.q j := by
      apply le_of_mul_le_mul_right _ hp0
      linarith only [h,lower]
    exact_mod_cast hl
  constructor
  · apply cmp
    have hr := mul_nonneg (Nat.cast_nonneg (α := ℝ) (128*grid i*s.r i)) (abs_nonneg (θ*s.q i-p))
    linarith only [h2,hr]
  apply cmp
  have hle : (a (grid i-1):ℝ) ≤ (grid i:ℝ)*s.T i := by exact_mod_cast s.cover i
  push_cast
  linarith only [h1,mul_le_mul_of_nonneg_right hle (abs_nonneg (θ*s.q i-p))]

lemma start_after (ha : StrictMono a) {i j : ℕ} (hij : i < j)
    (hi : 0 < s.q i) (hj : 0 < s.q j) (hne : s.q j ≠ s.q i) : i < s.start j := by
  have he := s.event j hj
  have hu := (s.divide ha hij hi hj hne).2
  have ht : 64*a (grid i-1) < 64*a (2*2^s.h j -1) := by
    apply lt_of_le_of_lt _ he.threshold
    nlinarith only [Nat.mul_le_mul hu he.large]
  have hlt : grid i - 1 < 2*2^s.h j-1 := ha.lt_iff_lt.mp
    (Nat.lt_of_mul_lt_mul_left ht)
  exact gm.lt_iff_lt.mp (lt_of_lt_of_le (by omega : grid i < 2*2^s.h j) (s.left_endpoint hj))

/-- Only the last occurrence of a denominator will be used. -/
def Final (i : ℕ) := 0 < s.q i ∧ ∀ j, i < j → s.q j ≠ s.q i

lemma last_exists {i : ℕ} (hi : 0 < s.q i) :
    ∃ j, i ≤ j ∧ s.Final j ∧ s.q j = s.q i := by
  let v := (range (s.q i ^ 2)).filter (fun j => s.q j = s.q i)
  have mem (j : ℕ) (hj : s.q j = s.q i) : j ∈ v := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,hj⟩
    have hh := (s.event _ (hi.trans_le hj.ge)).size
    rw [hj] at hh
    exact lt_of_le_of_lt (gm.id_le j) hh
  have hnv : v.Nonempty := ⟨_,mem i rfl⟩
  let j := v.max' hnv
  have he := (mem_filter.mp (max'_mem v hnv)).2
  refine ⟨j,le_max' v i (mem i rfl),⟨?_,?_⟩,he⟩
  · change 0 < s.q (v.max' hnv)
    rwa [he]
  intro l hl heq
  exact hl.not_ge (le_max' _ _ (mem l (heq.trans he)))

end AGrowth.Blocks.Signals
end
end

/-! ## PanelsPartition -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks.Signals

variable {a : ℕ → ℕ} {θ : ℝ} (s : Signals a θ)

def Safe (j : ℕ) := ∀ k, s.Final k → j ≤ s.start k ∨ k < j

lemma safe_end (ha : StrictMono a) {l : ℕ} (hl : s.Final l) : s.Safe (l+1) := by
  intro k hk
  rcases le_or_gt k l with hkl|hlk
  · exact Or.inr (by omega)
  exact Or.inl (s.start_after ha hlk hl.1 hk.1 (hl.2 k hlk))

lemma infinite_safe (ha : StrictMono a) : (setOf s.Safe).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨x,hx⟩
  by_cases he : s.Safe (x+1)
  · exact (Nat.not_succ_le_self x) (hx he)
  unfold Safe at he
  push Not at he
  obtain ⟨k,hk,_,h⟩ := he
  have hle : k+1 ≤ x := hx (s.safe_end ha hk)
  omega

def e := Nat.nth s.Safe
def t (j : ℕ) := s.e (j+1) - 1
lemma inc (ha : StrictMono a) : StrictMono s.e := Nat.nth_strictMono (s.infinite_safe ha)
lemma safe (ha : StrictMono a) (j : ℕ) : s.Safe (s.e j) :=
  Nat.nth_mem_of_infinite (s.infinite_safe ha) _
lemma next_min (ha : StrictMono a) {j k : ℕ} (hj : s.e j < k) (hk : s.Safe k) :
    s.e (j+1) ≤ k := by
  have hr : k ∈ Set.range s.e := by
    rw [e,Nat.range_nth_of_infinite (s.infinite_safe ha)]
    exact hk
  obtain ⟨i,rfl⟩ := hr
  exact (s.inc ha).monotone ((s.inc ha).lt_iff_lt.mp hj)
lemma advances (ha : StrictMono a) (j : ℕ) : s.e (j+1) = s.t j+1 :=
  (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_pos j) ((s.inc ha).id_le (j+1)))).symm
lemma et (ha : StrictMono a) (j : ℕ) : s.e j ≤ s.t j := by
  have h : s.e j < s.e (j+1) := s.inc ha (Nat.lt_succ_self _)
  rw [s.advances ha j] at h
  omega
lemma tm (ha : StrictMono a) : StrictMono s.t := by
  intro i j hij
  have h := s.inc ha (Nat.succ_lt_succ hij)
  change s.e (i+1) < s.e (j+1) at h
  rw [s.advances ha,s.advances ha] at h
  omega

lemma jump_end (ha : StrictMono a) {j l : ℕ} (hl : s.Final l) (hs : s.e j = s.start l) :
    s.t j = l := by
  have he := (s.inc ha) (Nat.lt_succ_self j)
  change s.e j < s.e (j+1) at he
  have hx : s.e (j+1) ≤ l+1 := s.next_min ha (by rw [hs]; exact Nat.lt_succ_of_le (s.start_le l))
    (s.safe_end ha hl)
  have hz := s.safe ha (j+1) _ hl
  rw [s.advances ha j] at he hx hz
  omega

lemma ordinary (ha : StrictMono a) {j : ℕ} (hj : ¬s.Final (s.t j)) :
    s.t j = s.e j ∧ ∀ l, s.Final l → s.e j ≤ l → s.e j < s.start l := by
  have h1 (l : ℕ) (hl : s.Final l) (he : s.e j ≤ l) : s.e j < s.start l := by
    have hle := (s.safe ha j _ hl).resolve_right he.not_gt
    exact lt_of_le_of_ne hle (fun hx => hj ((s.jump_end ha hl hx).symm ▸ hl))
  have h2 : s.Safe (s.e j+1) := by
    intro k hk
    rcases le_or_gt (s.e j) k with h|h
    · exact Or.inl (h1 k hk h)
    exact Or.inr (by omega)
  have h3 := s.next_min ha (Nat.lt_succ_self _) h2
  rw [s.advances ha] at h3
  have := s.et ha j
  exact ⟨by omega,h1⟩

lemma special (ha : StrictMono a) {j : ℕ} (hj : s.Final (s.t j)) :
    s.e j = s.start (s.t j) := by
  have hle := (s.safe ha j _ hj).resolve_right (s.et ha j).not_gt
  by_contra! hn
  have hlt := lt_of_le_of_ne hle hn
  have hsafe : s.Safe (s.start (s.t j)) := by
    intro k hk
    rcases lt_trichotomy k (s.t j) with h|h|h
    · exact Or.inr (s.start_after ha h hk.1 hj.1 (hk.2 _ h))
    · left; rw [h]
    exact Or.inl ((s.start_le _).trans (s.start_after ha h hj.1 hk.1 (hj.2 _ h)).le)
  have hh := (s.next_min ha hlt hsafe).trans (s.start_le _)
  rw [s.advances ha] at hh
  omega

open Classical in
def d (j : ℕ) := if s.Final (s.t j) then s.q (s.t j) else s.T (s.e j)
open Classical in
def cap (j : ℕ) := if s.Final (s.t j) then s.r (s.t j) else s.T (s.e j)

lemma dp (j : ℕ) : 0 < s.d j := by
  unfold d
  split_ifs with hj
  · exact hj.1
  exact s.tp _

lemma rp (j : ℕ) : 0 < s.cap j := by
  unfold cap
  split_ifs with hj
  · exact (s.event _ hj.1).rp
  exact s.tp _

lemma height (ha : StrictMono a) (j : ℕ) :
    grid (s.e (j+1))*s.d j ≤ 8192*a (grid (s.e j)-1) := by
  rw [s.advances ha,step]
  unfold d
  split_ifs with hj
  · have hle := s.left_endpoint hj.1
    rw [← s.special ha hj] at hle
    have h := (s.event _ hj.1).threshold
    nlinarith only [h,ha.monotone (Nat.sub_le_sub_right hle 1)]
  rw [(s.ordinary ha hj).1]
  nlinarith only [s.width (s.e j),Nat.zero_le (a (grid (s.e j)-1))]

lemma spacings (ha : StrictMono a) {i j : ℕ} (hij : i < j)
    (hi : s.d i < s.cap i) (hj : s.d j < s.cap j) :
    grid (s.e (i+1))*s.cap i ≤ s.d j := by
  classical
  have hfin (k : ℕ) (hk : s.d k < s.cap k) : s.Final (s.t k) := by
    by_contra h
    simp [d,cap,h] at hk
  have ei := hfin i hi
  have ej := hfin j hj
  have hx := s.tm ha hij
  rw [s.advances ha,step,cap,if_pos ei,d,if_pos ej]
  exact (s.divide ha hx ei.1 ej.1 (ei.2 _ hx)).1

end AGrowth.Blocks.Signals
end
end

/-! ## PanelsBill -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks.Signals

variable {a : ℕ → ℕ} {θ : ℝ} (s : Signals a θ)

lemma bill_witness (ha : StrictMono a) (j : ℕ) :
    s.q (s.e j) = 0 ∧ s.d j = s.T (s.e j) ∨
    ∃ u, grid (s.e j) ≤ 256*2^u ∧ (↑(2^u:ℕ):ℝ) ≤ 64*(s.d j:ℝ)*bill a θ (2^u) := by
  classical
  by_cases hj : s.Final (s.t j)
  · right
    refine ⟨s.h (s.t j),?_,?_⟩
    · rw [s.special ha hj]
      exact s.endpoint_small _
    rw [d,if_pos hj]
    have h := (s.event _ hj.1).left
    have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) (s.q (s.t j)))
      (bill_nonneg a θ (2^s.h (s.t j)))
    linarith only [hp,h]
  have hd : s.d j = s.T (s.e j) := if_neg hj
  by_cases he : s.q (s.e j) = 0
  · exact Or.inl ⟨he,hd⟩
  right
  obtain ⟨l,hl,hfin,hq⟩ := s.last_exists (Nat.pos_of_ne_zero he)
  have hle := (s.ordinary ha hj).2 l hfin hl
  refine ⟨s.h l,(gm hle).le.trans (s.endpoint_small _),?_⟩
  rw [hd]
  have hc : (s.q l:ℝ) ≤ 8*s.T (s.e j) := by
    rw [hq]
    exact_mod_cast (s.event _ (Nat.pos_of_ne_zero he)).short
  exact (s.event l hfin.1).left.trans (mul_le_mul_of_nonneg_right (by linarith only [hc])
    (bill_nonneg _ _ _))

lemma pay_left (ha : StrictMono a) (hs : Summable (fun i => phase θ (a i))) :
    Summable (fun j => (grid (s.e j):ℝ)/s.d j) := by
  let f := fun u : ℕ => 64*bill a θ (2^u)/(↑(2^u:ℕ):ℝ)
  have sh : Summable (fun u : ℕ => (16384:ℝ)*bill a θ (2^u)) := by
    simpa only [pow_one] using (summable_bills hs 1 (by decide)).mul_left 16384
  have sg := s.regular.comp_injective (s.inc ha).injective
  apply charge (b := f) (s.inc ha).injective (fun _ => by positivity) _
    (fun _ => mul_nonneg (by norm_num) (bill_nonneg _ _ _))
    (fun u => div_nonneg (mul_nonneg (by norm_num) (bill_nonneg _ _ _)) (by positivity)) sg sh
  · intro j
    rcases s.bill_witness ha j with ⟨he,hd⟩|⟨u,h1,h2⟩
    · left
      simp [he,hd]
    right
    have hp := s.dp j
    have hh : (0:ℝ) < ↑(2^u:ℕ) := by positivity
    have h3 : (1:ℝ)/s.d j ≤ f u := by
      rw [show f u = _ from (rfl : f u = 64*bill a θ (2^u)/(↑(2^u:ℕ):ℝ)),
        div_le_div_iff₀ (by positivity) hh]
      linarith only [h2]
    refine ⟨u,?_,?_⟩
    · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h3
        (Nat.cast_nonneg (α := ℝ) (grid (s.e j)))
    unfold f
    rw [← mul_div_assoc,div_le_iff₀ hh]
    have hx : (grid (s.e j):ℝ) ≤ 256*↑(2^u:ℕ) := by exact_mod_cast h1
    linarith only [mul_le_mul_of_nonneg_right hx (bill_nonneg a θ (2^u))]
  intro j
  simp only [Function.comp_apply]
  split_ifs <;> positivity

lemma pay_right (ha : StrictMono a) (hs : Summable (fun i => phase θ (a i))) :
    Summable (fun j => (grid (s.e (j+1)):ℝ)/s.cap j) := by
  classical
  have sh : Summable (fun j => bill a θ (grid j)) := by
    simpa only [grid_formula] using summable_bills hs 7 (by decide)
  have h1 := (sh.comp_injective (s.tm ha).injective).mul_left ((2:ℝ)^24)
  have h2 := (s.pay_left ha hs).mul_left 128
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h1.add h2)
  intro j
  change _ ≤ 2^24*bill a θ (grid (s.t j)) + 128*((grid (s.e j):ℝ)/s.d j)
  rw [s.advances ha,step,cap]
  split_ifs with hj
  · exact (s.event _ hj.1).paid.trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (bill_nonneg _ _ _)) ?_
  rw [d,if_neg hj,(s.ordinary ha hj).1]
  push_cast
  exact le_of_eq (mul_div_assoc _ _ _)

def plan (ha : StrictMono a) (hs : Summable (fun i => phase θ (a i))) :
    Plan (fun i => (a i:ℝ)) where
  e := s.e
  d := s.d
  r := s.cap
  inc := s.inc ha
  dp := s.dp
  rp := s.rp
  height := ⟨8192,by norm_num,fun j => by exact_mod_cast s.height ha j⟩
  left := s.pay_left ha hs
  right := s.pay_right ha hs
  spacing := fun _ _ => s.spacings ha

end AGrowth.Blocks.Signals
end
end

/-! ## EdgeOverlap -/
section
open Finset Filter
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ}

lemma rho_prod : (rho-1)*(rho-1) = 2 := by nlinarith only [rho_quad]
lemma rho_sum : 1+1/rho = rho-1 := by linarith only [rho_ident]

lemma ASeq.overlap_low (h : ASeq a) (ha : Low a) :
    ∀ᶠ n : ℕ in atTop, a n ≤ ∑ i ∈ range n, a i := by
  obtain ⟨B,hB,hb⟩ := packing_lower h (show 1 ≤ rho by linarith [rho_gt]) ha.ceiling
  let C := (4:ℝ)^rho*B
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [ha C hc,eventually_ge_atTop 2] with n hn hn2
  let u := n/2
  have hu : 0 < u := by unfold u; omega
  have hn' : (n:ℝ)+1 ≤ 4*(u:ℝ) := by exact_mod_cast (show n+1 ≤ 4*u by unfold u; omega)
  have hl := hb (u-1)
  rw [show (↑(u-1:ℕ):ℝ)+1 = u by exact_mod_cast Nat.sub_add_cancel hu,rho_sum] at hl
  have hr : (u:ℝ)^rho ≤ (u:ℝ)*(B*(a (u-1):ℝ)) := by
    calc
      _ = (u:ℝ)^(1:ℝ)*(u:ℝ)^(rho-1) := by rw [← Real.rpow_add (by positivity), show 1+(rho-1) = rho by ring]
      _ = (u:ℝ)*(u:ℝ)^(rho-1) := by rw [Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have he : (a n:ℝ) ≤ (u:ℝ)*(a (u-1):ℝ) := by
    apply le_of_mul_le_mul_left _ hc
    apply hn.trans
    apply (Real.rpow_le_rpow (by positivity) hn' rho_pos.le).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply (mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 4^rho)).trans
    exact le_of_eq (by unfold C; ring)
  let s := Finset.Ico u (2*u)
  have hs : s ⊆ range n := fun i hi =>
    mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 (by unfold u; omega))
  calc
    _ ≤ u*a (u-1) := by exact_mod_cast he
    _ = ∑ _i ∈ s, a (u-1) := by
      have hh : s.card = u := by dsimp [s]; rw [Nat.card_Ico]; omega
      simp [hh]
    _ ≤ ∑ i ∈ s, a i := sum_le_sum fun _ hi =>
      h.1.monotone ((Nat.sub_le u _).trans (mem_Ico.mp hi).1)
    _ ≤ _ := sum_le_sum_of_subset hs

end AGrowth
end
end

/-! ## EdgeScarce -/
section
open Finset Filter
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ}

lemma Low.cutoff (ha : Low a) :
    ∀ᶠ d : ℕ in atTop, ∃ L : ℕ, 8*d ≤ L ∧ L ≤ d^2 ∧
      8*a (2*d-1) ≤ d*L ∧ 4*a (L-1) < d^2*L := by
  let F : ℝ := 9^(rho-1)
  have hf : 0 < F := by unfold F; positivity
  have hr : 1 ≤ rho-1 := by linarith [rho_gt]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ha (2^rho) (by positivity))
  obtain ⟨P,hP⟩ := eventually_atTop.mp (ha (8*F) (by positivity))
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (eventually_rpow
    (show 0 < 2-(rho-1) by linarith [rho_ub]) 9)
  filter_upwards [eventually_gt_atTop (M+P+J)] with d hd
  have hd' : 0 < d := by omega
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd'
  have dp : (0:ℝ) < d := by positivity
  have ht := hJ (d-1) (by omega)
  rw [show (↑(d-1:ℕ):ℝ)+1 = d by exact_mod_cast Nat.sub_add_cancel hd'] at ht
  have he : (d:ℝ) ≤ (d:ℝ)^(rho-1) := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 hr
  let L := ⌈8*(d:ℝ)^(rho-1)⌉₊
  have hl : 8*(d:ℝ)^(rho-1) ≤ L := Nat.le_ceil _
  have hl' : (L:ℝ) ≤ 9*(d:ℝ)^(rho-1) := by
    have hh : (L:ℝ) < 8*(d:ℝ)^(rho-1)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hh,h1,he]
  have hdL : 8*d ≤ L := by exact_mod_cast (show 8*(d:ℝ) ≤ L by linarith only [he,hl])
  have hLp : 0 < L := by omega
  refine ⟨L,hdL,?_,?_,?_⟩
  · have hl2 : (L:ℝ) ≤ (d:ℝ)^2 := by
      apply hl'.trans
      apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (d:ℝ)^(rho-1))).trans
      rw [←Real.rpow_add dp,sub_add_cancel,Real.rpow_two]
    exact_mod_cast hl2
  · have ha1 := hM (2*d-1) (by omega)
    rw [show (↑(2*d-1:ℕ):ℝ)+1 = 2*(d:ℝ) by
        exact_mod_cast Nat.sub_add_cancel (show 1 ≤ 2*d by omega),
      Real.mul_rpow (by norm_num) dp.le] at ha1
    have hu := le_of_mul_le_mul_left ha1 (by positivity : (0:ℝ) < 2^rho)
    have ht' : (d:ℝ)*(d:ℝ)^(rho-1) = (d:ℝ)^rho := by
      conv_lhs => lhs; rw [←Real.rpow_one (d:ℝ)]
      rw [←Real.rpow_add dp,show 1+(rho-1) = rho by ring]
    have hx : 8*(a (2*d-1):ℝ) ≤ (d:ℝ)*L := by
      linarith only [hu,ht',mul_le_mul_of_nonneg_left hl dp.le]
    exact_mod_cast hx
  have ha2 := hP (L-1) (by omega)
  rw [show (↑(L-1:ℕ):ℝ)+1 = L by exact_mod_cast Nat.sub_add_cancel hLp] at ha2
  have ht2 := Real.rpow_le_rpow (Nat.cast_nonneg _) hl' (zero_le_one.trans hr)
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul dp.le,rho_prod,Real.rpow_two] at ht2
  have hl2 : (L:ℝ)^rho ≤ F*(d:ℝ)^2*L := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ht2 (Nat.cast_nonneg (α := ℝ) L))
    conv_rhs => rhs; rw [←Real.rpow_one (L:ℝ)]
    rw [←Real.rpow_add (by positivity),sub_add_cancel]
  have hx : 4*(a (L-1):ℝ) < (d:ℝ)^2*L := by
    apply lt_of_mul_lt_mul_left _ hf.le
    linarith only [ha2,hl2,show (0:ℝ) < F*(d:ℝ)^2*L by positivity]
  exact_mod_cast hx

theorem ASeq.scarce_low (h : ASeq a) (ha : Low a) :
    ∀ᶠ d : ℕ in atTop, d < misses a d (d^2) := by
  filter_upwards [ha.cutoff,eventually_gt_atTop 0] with d hcut hd0
  obtain ⟨L,h8,hl,hA,hB⟩ := hcut
  by_contra! hmiss
  have hmr := (misses_mono a d (show 2*d ≤ d^2 by omega)).trans hmiss
  have hmn := (misses_mono a d hl).trans hmiss
  have hr : d ≤ 2*d - misses a d (2*d) := by omega
  have hn : L ≤ 2*(L - misses a d L - 2*d) := by omega
  have hcrowd := h.crowd hd0 (2*d) L
  have hstep : d^2*L ≤ 2 * (2*d * a (2*d-1) + a (L-1)) := by
    calc
      _ ≤ d^2*(2*(L - misses a d L - 2*d)) := Nat.mul_le_mul_left _ hn
      _ = 2*(d*(d*(L - misses a d L - 2*d))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left d
        (Nat.mul_le_mul_right _ hr)).trans hcrowd)
  nlinarith only [hstep, Nat.mul_le_mul_left d hA,hB]


end AGrowth
end
end

/-! ## EdgeExtract -/
section
open Finset Filter Topology
open Erdos254 Erdos254.PiecewiseAssembly Erdos254.InfiniteCoinCover
open Erdos254.BFWFromSpectral Erdos254.ConditionalBohrCriterion
noncomputable section
namespace AGrowth.Edge

variable {a : ℕ → ℕ} {θ : ℝ}

lemma eventually_enough (h : ASeq a) (hg : Low a) :
    ∀ᶠ k : ℕ in atTop, Enough (Set.range a) k := by
  filter_upwards [h.scarce_low hg] with k hk
  let U := (range (k^2)).filter (fun i => ¬ k ∣ a i)
  refine ⟨U.image a, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact ⟨i,rfl⟩
  · rw [card_image_of_injective _ h.1.injective]
    exact hk.le
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2

private lemma divisor_tail {d : ℕ} (hm : ∀ n, misses a d n < d) :
    ∃ M : ℕ, ∀ i ≥ M, d ∣ a i := by
  let T := Set.range (misses a d)
  have hn : T.Nonempty := ⟨_, 0, rfl⟩
  have hb : BddAbove T := ⟨d, fun _ ⟨i, hi⟩ => hi ▸ (hm i).le⟩
  obtain ⟨M, hM⟩ := Nat.sSup_mem hn hb
  refine ⟨M, fun i h => ?_⟩
  by_contra hn'
  have hle : misses a d (i+1) ≤ misses a d M := by
    rw [hM]
    exact le_csSup hb ⟨i+1,rfl⟩
  have he : misses a d (i+1) = misses a d i + 1 := by
    unfold misses
    rw [range_add_one, filter_insert, if_pos hn', card_insert_of_notMem]
    exact fun h => (Nat.lt_irrefl i) (mem_range.mp (mem_filter.mp h).1)
  have := misses_mono a d h
  omega

private lemma divisor_enough (h : ASeq a) {d k n : ℕ}
    (hd : 0 < d) (_hk : 2 ≤ k) (hb : misses a d n < d)
    (hc : d*k ≤ misses a (d*k) n) : Enough (scaled a d) k := by
  let V := (range n).filter (fun i => ¬ d*k ∣ a i)
  let W := (range n).filter (fun i => ¬ d ∣ a i)
  let U := V \ W
  let f := fun i => a i / d
  have hv : ∀ i ∈ U, d*f i = a i ∧ ¬d*k ∣ a i := by
    intro i hi
    obtain ⟨hiV,hiW⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hiN,hiD⟩ := mem_filter.mp hiV
    have hdiv : d ∣ a i := by
      by_contra hu
      exact hiW (mem_filter.mpr ⟨hiN,hu⟩)
    exact ⟨Nat.mul_div_cancel' hdiv,hiD⟩
  refine ⟨U.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact ⟨i,(hv i hi).1.symm⟩
  · have hinj : Set.InjOn f U := by
      intro i hi j hj he
      apply h.1.injective
      rw [← (hv i hi).1, ← (hv j hj).1, he]
    rw [card_image_iff.mpr hinj]
    have hu : V.card ≤ U.card + W.card := card_le_card_sdiff_add_card
    change W.card < d at hb
    change d*k ≤ V.card at hc
    nlinarith
  · intro y hy hdiv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (hv i hi).2 (by rw [← (hv i hi).1]; exact Nat.mul_dvd_mul_left _ hdiv)

/-- Extract a normalized ambient set meeting all the finite modular tests,
retaining an entire tail up to a common divisor. -/
theorem normalize (h : ASeq a) (hg : Low a) :
    ∃ S : Set ℕ, Free S ∧ (∀ k ≥ 2, Enough S k) ∧
      ∃ w : ℕ → ℕ, StrictMono w ∧ Set.range w ⊆ S ∧
        ∀ c : ℕ, Within (fun n => w (5*n+c)) a := by
  let D : Set ℕ := {d | 0 < d ∧ ∀ n, misses a d n < d}
  have hn : D.Nonempty := ⟨1, by decide, by simp [misses]⟩
  obtain ⟨L,hL⟩ := eventually_atTop.1 (h.scarce_low hg)
  have hb : BddAbove D := by
    refine ⟨L, fun d hd => ?_⟩
    by_contra! hx
    exact (hL d hx.le).not_ge (hd.2 _).le
  let d := sSup D
  obtain ⟨hd, hm⟩ := show d ∈ D from Nat.sSup_mem hn hb
  obtain ⟨M, hM⟩ := divisor_tail hm
  let w := fun i => a (i+M)/d
  have hw : ∀ i, d*w i = a (i+M) := fun i => Nat.mul_div_cancel' (hM _ (by omega))
  refine ⟨scaled a d, scaled_free h hd, ?_, w, ?_, ?_, ?_⟩
  · intro k hk
    have hnd : d*k ∉ D := by
      intro he
      have hl : d*k ≤ d := le_csSup hb he
      nlinarith
    have hbad : ¬∀ n, misses a (d*k) n < d*k :=
      fun hu => hnd ⟨Nat.mul_pos hd (by omega),hu⟩
    push Not at hbad
    obtain ⟨n, hn⟩ := hbad
    exact divisor_enough h hd hk (hm n) hn
  · intro i j hij
    have ht := h.1 (show i+M < j+M by omega)
    rw [← hw, ← hw] at ht
    exact Nat.lt_of_mul_lt_mul_left ht
  · rintro x ⟨i,rfl⟩
    exact ⟨i+M,(hw i).symm⟩
  · intro c
    exact Within.of_progression (d := 5) (c := c+M) (r := d) h.1
      (fun i => by simp only [w, add_assoc])

/-- Once N is large, an accurate fit cannot have q² ≤ N. -/
theorem no_small_fit (ha : ASeq a) (hc : Low a) (hi : Aperiodic θ)
    (hs : Summable (fun i => phase θ (a i))) :
    ∀ᶠ N : ℕ in atTop, ∀ T q : ℕ, 0 < T → (∀ i < N, a i ≤ N*T) →
      Fits θ N T q → N < q^2 := by
  classical
  obtain ⟨s, ht⟩ := summable_iff_vanishing_norm.mp hs (1/8) (by norm_num)
  obtain ⟨d, hd⟩ := eventually_atTop.1 (ha.scarce_low hc)
  filter_upwards [hi.large (d + 2*s.card)] with N hN T q hT hbd hfit
  have hq := hN T q hT hfit
  obtain ⟨p, hp, _, he⟩ := hfit
  by_contra! hq2
  let u := range (q^2) \ s
  let w := (range (q^2)).filter (fun i => ¬ q ∣ a i)
  let v := w \ s
  have hsmall : ∑ i ∈ u, phase θ (a i) < 1/8 := by
    have h := ht u (Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2)
    rw [Real.norm_eq_abs] at h
    exact (abs_lt.mp h).2
  have hv : v ⊆ u := by
    intro i hi
    obtain ⟨hw, hs⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨(mem_filter.mp hw).1, hs⟩
  have hsize : 2*v.card ≤ q := by
    apply nonmultiples_small (fun _ _ => phase_nonneg _ _) hsmall hv
    intro i hiv
    obtain ⟨hir, hnd⟩ := mem_filter.mp (Finset.mem_sdiff.mp hiv).1
    have hiN := lt_of_lt_of_le (mem_range.mp hir) hq2
    have hi' : (a i:ℝ) ≤ (N:ℝ)*T := by exact_mod_cast hbd i hiN
    refine hp.phase_lb ?_ hnd
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi' (by norm_num : (0:ℝ) ≤ 8))
      (abs_nonneg _)).trans he
  have hw : w.card ≤ v.card + s.card := card_le_card_sdiff_add_card
  have hm : q < w.card := hd q (by omega)
  omega

lemma bounded_gaps {a : ℕ → ℕ} (ha : ASeq a) (hg : Low a) :
    BoundedGaps (Set.range a) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha.overlap_low hg)
  have hbound : ∀ b ∈ Set.range a, 1 ≤ b →
      b ≤ (∑ x ∈ smallerCoins (Set.range a) b, x) + a N := by
    rintro _ ⟨i,rfl⟩ _
    rcases le_total i N with hi | hi
    · exact (ha.1.monotone hi).trans (Nat.le_add_left _ _)
    have hsub : (Finset.range i).image a ⊆ smallerCoins (Set.range a) (a i) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha.pos j,ha.1 (Finset.mem_range.mp hj)⟩,
        ⟨j,rfl⟩⟩
    calc
      a i ≤ ∑ j ∈ Finset.range i, a j := hN i hi
      _ = ∑ y ∈ (Finset.range i).image a, y := by rw [Finset.sum_image ha.1.injective.injOn]
      _ ≤ ∑ y ∈ smallerCoins (Set.range a) (a i), y := Finset.sum_le_sum_of_subset hsub
      _ ≤ _ := Nat.le_add_right _ _
  refine ⟨a N,fun n => ?_⟩
  obtain ⟨s,hs,hlo,hhi⟩ := infinite_prefix_growth_gives_syndetic_subsetSums
    (Set.range a) (a N) (Set.infinite_range_of_injective ha.1.injective) hbound n
  exact ⟨_,⟨s,hs,rfl⟩,hlo,hhi⟩

/-- A necessary structural property under a subcritical upper bound, without doubling. -/
theorem extract_rotation {a : ℕ → ℕ} (ha : ASeq a) (hm : Low a) :
    ∃ b, Within b a ∧ ASeq b ∧ ∃ θ, Aperiodic θ ∧ Summable (fun i => phase θ (b i)) := by
  classical
  by_contra hf
  obtain ⟨S,hs,hen,w,hw,hsub,hwithin⟩ := normalize ha hm
  have hwa : ASeq w := ⟨hw,hs.mono hsub⟩
  let R := Set.range (block w 0)
  have hsmall : ∀ c, Low (block w c) :=
    fun c => (hwithin c).low hm
  obtain ⟨M,hmod⟩ := enlarge hen (eventually_enough (block_A hwa 0) (hsmall 0))
  let C := R ∪ {x | x ∈ S ∧ x ≤ M}
  have hC : C ⊆ S := Set.union_subset (block_sub hsub 0) (fun _ hy => hy.1)
  have hdiv : Diverges C := phase_lift (block_A hwa 0) Set.subset_union_left
    (fun θ ht hsum => hf ⟨_,hwithin 0,block_A hwa 0,θ,ht,hsum⟩)
  let B := fun i => Set.range (block w (5*M+i))
  have bS (i : ℕ) : B i ⊆ S := block_sub hsub _
  have bg (i : ℕ) : BoundedGaps (B i) := bounded_gaps (block_A hwa _) (hsmall _)
  have h01 : Disjoint (B 1) (B 2) := block_disjoint hw (by omega)
  have h13 : Disjoint (B 1) (B 3) := block_disjoint hw (by omega)
  have h23 : Disjoint (B 2) (B 3) := block_disjoint hw (by omega)
  have hCi (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) : Disjoint (B i) C :=
    block_early hwa S (by omega) (by omega)
  have h4i (i : ℕ) (hi : i ≤ 3) : Disjoint (B 4) (B i) := block_disjoint hw (by omega)
  obtain ⟨N,hN⟩ := completion (bg 1) (bg 2) (bg 3) hmod hdiv h01
    (disjoint_sup_left.mpr ⟨hCi 1 (by decide) (by decide), hCi 2 (by decide) (by decide)⟩)
    (disjoint_sup_left.mpr ⟨h13, h23⟩) (hCi 3 (by decide) (by decide)).symm
  let U := B 1 ∪ B 2 ∪ C ∪ B 3
  have hu : U ⊆ S := Set.union_subset (Set.union_subset
    (Set.union_subset (bS 1) (bS 2)) hC) (bS 3)
  have hd : Disjoint (B 4) U := disjoint_sup_right.mpr
    ⟨disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr ⟨h4i 1 (by decide),h4i 2 (by decide)⟩,
      hCi 4 (by decide) (by decide)⟩,h4i 3 (by decide)⟩
  let y := block w (5*M+4) N
  have hy : y ∈ B 4 := ⟨N,rfl⟩
  have hbig : N ≤ y := (Nat.le_succ N).trans ((block_A hwa _).index N)
  obtain ⟨s, hsu, he⟩ := hN y hbig
  have hys := hs y (bS 4 hy) s (fun _ hi => hu (hsu _ hi)) he
  exact Set.disjoint_left.mp hd hy (hsu _ hys)

end AGrowth.Edge
end
end

/-! ## EdgeSavings -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

def billBound (K : ℕ) := 64^4 * K^2 * 2^10 * 32^10

lemma companion_gain {q N H T K A : ℕ}
    (hs : N ≤ q^2) (hb : q*N ≤ 64*A) (ha : A^2 ≤ K*(2*H)^5) (hq : q*H ≤ 32*T) :
    N^11 ≤ billBound K * T^10 := by
  calc
    N^11 = N^7*N^4 := by ring
    _ ≤ (q^2)^7 * N^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 7)
    _ = q^10 * (q*N)^4 := by ring
    _ ≤ q^10 * (64*A)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = q^10 * 64^4 * (A^2)^2 := by ring
    _ ≤ q^10 * 64^4 * (K * (2*H)^5)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)
    _ = 64^4 * K^2 * 2^10 * (q*H)^10 := by ring
    _ ≤ 64^4 * K^2 * 2^10 * (32*T)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq 10)
    _ = _ := by unfold billBound; ring

lemma geometric_gain {N K T j : ℕ} (hk : 0 < K) (ht : 0 < T)
    (he : N = grid j) (hb : N^11 ≤ billBound K*T^10) :
    (N:ℝ)/T ≤ (billBound K:ℝ)*(2/3:ℝ)^j := by
  have hc : 0 < billBound K := by unfold billBound; positivity
  have hN : ((3/2:ℝ)^j)^10 ≤ N := by
    rw [←pow_mul, mul_comm j 10, pow_mul,he,grid,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have hu : ((N:ℝ)*(3/2:ℝ)^j)^10 ≤ ((billBound K:ℝ)*T)^10 := by
    rw [mul_pow,mul_pow]
    apply (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ (N:ℝ)^10)).trans
    rw [←pow_succ]
    exact_mod_cast hb.trans (Nat.mul_le_mul_right _
      (by simpa using Nat.pow_le_pow_right hc (by decide : 1 ≤ 10)))
  have ht' : (0:ℝ) < T := by positivity
  have h : (N:ℝ)*(3/2:ℝ)^j ≤ (billBound K:ℝ)*T := by
    by_contra! h
    exact hu.not_gt (pow_lt_pow_left₀ h (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by decide : 10 ≠ 0))
  rw [show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num, inv_pow,← div_eq_mul_inv,
    div_le_div_iff₀ ht' (by positivity)]
  exact h

end AGrowth.Blocks
end
end

/-! ## EdgeSignal -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks
variable {a : ℕ → ℕ} {θ : ℝ}

theorem signals_low (ha : ASeq a) (hm : Low a) (hi : Aperiodic θ)
    (hs : Summable (fun i => phase θ (a i))) : Nonempty (Signals a θ) := by
  obtain ⟨K,hK,hk⟩ := hm.square
  choose T ht hbd hT using fun j => fine_width ha (gp j)
  let g := fun j : ℕ =>
    8000 * bill a θ (grid j) + (billBound K:ℝ)*(2/3:ℝ)^j
  have hg (j : ℕ) : 0 ≤ g j :=
    add_nonneg (mul_nonneg (by norm_num) (bill_nonneg _ _ _)) (by positivity)
  have sg : Summable g := by
    have h1 : Summable (fun j => bill a θ (grid j)) := by
      simpa only [grid_formula] using (summable_bills hs 7 (by decide))
    have h2 : Summable (fun j : ℕ => (2/3:ℝ)^j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.mul_left 8000).add (h2.mul_left _)
  have split : ∀ᶠ j : ℕ in atTop, (grid j:ℝ)/T j ≤ g j ∨
      ∃ q h r, 0 < q ∧ Event a θ (grid j) (T j) q h r := by
    filter_upwards [grid_tends.eventually (eventually_ge_atTop 16),
      grid_tends.eventually (eventually_ge_atTop (64*a 0)),
      grid_tends.eventually (hi.large 1024),
      grid_tends.eventually (Edge.no_small_fit ha hm hi hs)] with j hn hn' hl hnq
    let N := grid j
    have hp := gp j
    have ht' := ht j
    by_cases hc : 4000*(T j:ℝ)*bill a θ N < N
    · obtain ⟨q,hfit⟩ := fit_of_narrow hn ht' ha.1 (hbd j) hc
      have hq2 := hnq (T j) q ht' (hbd j) hfit
      have hq : 0 < q ∧ q ≤ 8*T j := by
        obtain ⟨_,hpp,hqt,_⟩ := hfit
        exact ⟨hpp.1,hqt⟩
      have hTmin : 128 ≤ T j := by have := hl _ _ ht' hfit; omega
      have hmx : q*N ≤ 16*a (N-1) := by
        nlinarith only [hT j,Nat.mul_le_mul_right N hq.2]
      obtain ⟨u,hun,hub,hul⟩ := choose_companion ha hn' hq.1 hmx
        (show N = 2^(j*7) by rw [pow_mul]; exact grid_formula j)
      let H := 2^u
      rcases le_or_gt (H:ℝ) (8*(q:ℝ)*bill a θ H) with hb | hb
      · obtain ⟨r,hr,hpaid,hp'⟩ := allowance hn hTmin hi ha.1 (hbd j) hc hfit
        exact Or.inr ⟨q,u,r,hq.1,hn,hq2,hq.2,hmx,hr,hpaid,hp',hun,hul,hb⟩
      have hqt := two_blocks ha hfit (hbd j) hun hp hub hc hb
      have hsmall := companion_gain hq2.le hul.le (hk _ (by positivity)) hqt
      left
      exact (geometric_gain hK ht' (j := j) rfl hsmall).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num) (bill_nonneg _ _ _)))
    left
    apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ (billBound K:ℝ)*(2/3:ℝ)^j))
    apply (div_le_iff₀ (by positivity : (0:ℝ) < T j)).mpr
    have hb0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (T j)) (bill_nonneg a θ N)
    change (N:ℝ) ≤ 8000 * bill a θ N * T j
    linarith only [hb0,le_of_not_gt hc]
  obtain ⟨m,hM⟩ := eventually_atTop.mp split
  have pick (j : ℕ) : ∃ q h r : ℕ,
      (0 < q → Event a θ (grid j) (T j) q h r) ∧
      (m ≤ j → q = 0 → (grid j:ℝ)/T j ≤ g j) := by
    by_cases hj : m ≤ j
    · rcases hM j hj with h|⟨q,h,r,hq,he⟩
      · exact ⟨0,0,0,by omega,fun _ _ => h⟩
      exact ⟨q,h,r,fun _ => he,fun _ hx => (hq.ne' hx).elim⟩
    exact ⟨0,0,0,by omega,fun h => (hj h).elim⟩
  choose q h r hev hreg using pick
  refine ⟨⟨T,q,h,r,ht,hT,fun i => hbd _ _ (Nat.sub_lt (gp i) (by decide)),hev,?_⟩⟩
  apply sg.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop m] with j hj
  split_ifs with hq
  · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hreg j hj hq
  simpa using hg j

end AGrowth.Blocks
end
end

/-! ## PanelsResult -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks
variable {a u : ℕ → ℕ} {b : ℕ → ℝ}

theorem lift_plan (p : Plan (fun i => (u i:ℝ))) (hw : Within u a)
    (hb : Below a b) (hm : Monotone b) : Nonempty (Plan b) := by
  obtain ⟨L,_,hl⟩ := hw
  obtain ⟨k,hk⟩ := (grid_tends.eventually (eventually_ge_atTop L)).exists
  obtain ⟨C,hC,h⟩ := hb
  obtain ⟨B,hB,h1⟩ := p.height
  have hp := gp k
  have hp' : (0:ℝ) < grid k := by positivity
  refine ⟨⟨fun j => k+p.e j,fun j => grid k*p.d j,p.r,
    fun _ _ hij => Nat.add_lt_add_left (p.inc hij) _,fun j => Nat.mul_pos hp (p.dp j),p.rp,
    ⟨(grid k:ℝ)^2*B*C,by positivity,?_⟩,?_,?_,?_⟩⟩
  · intro j
    have hu := hl (grid (p.e j)-1)
    rw [Nat.sub_add_cancel (gp _)] at hu
    have hu' : (u (grid (p.e j)-1):ℝ) ≤ C*b (grid (k+p.e j)-1) := by
      refine le_trans (by exact_mod_cast hu) ((h _).trans (mul_le_mul_of_nonneg_left (hm ?_) hC.le))
      rw [combine]
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ hk) 1
    have hx := (h1 j).trans (mul_le_mul_of_nonneg_left hu' hB.le)
    rw [combine k (p.e (j+1))]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (grid k:ℝ))]
  · apply p.left.congr
    intro j
    simp only [combine k,Nat.cast_mul]
    exact (mul_div_mul_left _ _ hp'.ne').symm
  · apply (p.right.mul_left (grid k:ℝ)).congr
    intro j
    simp only [combine k,Nat.cast_mul,mul_div_assoc]
  intro i j hij hi hj
  rw [combine]
  have hdi := lt_of_le_of_lt (Nat.le_mul_of_pos_left (p.d i) hp) hi
  have hdj := lt_of_le_of_lt (Nat.le_mul_of_pos_left (p.d j) hp) hj
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (p.spacing _ _ hij hdi hdj)

theorem necessary (ha : Standard a) (hm : Monotone b) (hg : Below a b)
    (hc : Subcritical b) : Nonempty (Plan b) := by
  have hw := hg.low hc
  obtain ⟨u,hu,hau,θ,hi,hs⟩ := Edge.extract_rotation (standard_iff.mp ha) hw
  obtain ⟨s⟩ := signals_low hau (hu.low hw) hi hs
  exact lift_plan (s.plan hau.1 hs) hu hg hm

/-- A criterion for arbitrary nondecreasing upper bounds satisfying b = o(n^(1+√2)).
There is no regularity requirement on b(n)/n or on the gaps of a. -/
theorem general_ceiling (hb : ∀ i, 0 < b i) (hm : Monotone b)
    (hc : Subcritical b) :
    (∃ a : ℕ → ℕ, Standard a ∧ ∃ C : ℝ, 0 < C ∧ ∀ i, (a i:ℝ) ≤ C*b i) ↔
    Nonempty (Plan b) := by
  constructor
  · rintro ⟨a,ha,hg⟩
    exact necessary ha hm hg hc
  exact sufficient hb hm

end AGrowth.Blocks
end
end

/-! ## PanelsMain -/
section
noncomputable section
namespace AGrowth.Blocks
variable {b : ℕ → ℝ}

/-- Sufficiency has no growth restriction. -/
theorem bounded_sufficient (hb : ∀ n, 0 < b n) (hm : Monotone b)
    (h : ∃ C : ℝ, ∀ H, value b H ≤ C) :
    ∃ a : ℕ → ℕ, Standard a ∧ ∃ K : ℝ, 0 < K ∧ ∀ n, (a n:ℝ) ≤ K*b n :=
  sufficient hb hm ((path_iff hb).mp (path_of_finite hb (value_iff.mp h)))

theorem cost_test (hb : ∀ i, 0 < b i) (hm : Monotone b)
    (hc : Subcritical b) :
    (∃ a : ℕ → ℕ, Standard a ∧ ∃ K : ℝ, 0 < K ∧ ∀ i, (a i:ℝ) ≤ K*b i) ↔
      ∃ (e : ℕ → ℕ) (f : ℕ → Bool), StrictMono e ∧ Summable (cost b e f) :=
  (general_ceiling hb hm hc).trans (path_iff hb).symm

/-- Erdős's 1977 growth problem (I), for all positive nondecreasing bounds satisfying
b = o(n^(1+√2)). The right hand side only uses finitely many entries of b at each H. -/
theorem dynamic_test (hb : ∀ i, 0 < b i) (hm : Monotone b)
    (hc : Subcritical b) :
    (∃ a : ℕ → ℕ, Standard a ∧ ∃ K : ℝ, 0 < K ∧ ∀ i, (a i:ℝ) ≤ K*b i) ↔
      ∃ C : ℝ, ∀ H : ℕ, value b H ≤ C :=
  (cost_test hb hm hc).trans ((finite_iff hb).trans value_iff.symm)

end AGrowth.Blocks
end
end

/-! ## PeakBudget -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Peak

variable {q m : ℕ}

lemma extra (q m i : ℕ) :
    (digit q m i-1)*16^(band m i) ≤ 4*q*m := by
  unfold digit
  split_ifs with hi
  · have h : width m i + i%width m i ≤ 4*(m/16^(band m i)) := by
      have hh := Nat.mod_lt i (wpos m i)
      have h1 := hi.2
      unfold width at *
      omega
    apply le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q h))
    nlinarith only [Nat.mul_le_mul_left q (Nat.div_mul_le_self m (16^(band m i)))]
  simp

lemma layer_cost (hm : 0 < m) (q : ℕ) (s : Finset ℕ) (j : ℕ) :
    (∑ i ∈ s.filter (fun i => band m i = j), (digit q m i-1))*2^j ≤ 32*q*m^2 := by
  let P := s.filter (fun i => band m i = j)
  have hs : P ⊆ range (m*8^(j+1)) := by
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact mem_range.mpr (band_big hm _)
  have hcard : P.card ≤ m*8^(j+1) := (card_le_card hs).trans (card_range _).le
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 8^j)
  rw [mul_assoc,← mul_pow]
  change (∑ i ∈ P, (digit q m i-1))*16^j ≤ _
  rw [sum_mul]
  calc
    _ ≤ ∑ _i ∈ P, 4*q*m := by
      refine sum_le_sum (fun i hi => ?_)
      rw [← (mem_filter.mp hi).2]
      exact extra _ _ _
    _ = P.card*(4*q*m) := by rw [sum_const,smul_eq_mul]
    _ ≤ m*8^(j+1)*(4*q*m) := Nat.mul_le_mul_right _ hcard
    _ = _ := by ring

lemma pool (hm : 0 < m) (q : ℕ) (s : Finset ℕ) :
    (∑ i ∈ s, (digit q m i-1)) ≤ 64*q*m^2 := by
  let J := s.image (band m)
  have hroute : ∀ i ∈ s, band m i ∈ J := fun _ hi => mem_image_of_mem _ hi
  have hpay (j : ℕ) :
      (↑(∑ i ∈ s.filter (fun i => band m i = j), (digit q m i-1)):ℝ) ≤
      (32*(q:ℝ)*m^2)*(1/2:ℝ)^j := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact_mod_cast layer_cost hm q s j
  have hgg : (∑ j ∈ J, (1/2:ℝ)^j) ≤ 2 := by
    have hgeo : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply (hgeo.sum_le_tsum _ (fun _ _ => by positivity)).trans
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num
  rw [← sum_fiberwise_of_maps_to hroute]
  have ht := sum_le_sum (s := J) (fun j _ => hpay j)
  rw [← mul_sum] at ht
  have he := ht.trans (mul_le_mul_of_nonneg_left hgg
    (show 0 ≤ 32*(q:ℝ)*m^2 by positivity))
  rw [show 32*(q:ℝ)*m^2*2 = 64*(q:ℝ)*m^2 by ring] at he
  exact_mod_cast he

lemma digit_budget (hm : 0 < m) (q : ℕ) (s : Finset ℕ) :
    (∑ i ∈ s, digit q m i) ≤ s.card + 64*q*m^2 := by
  apply le_trans _ (Nat.add_le_add_left (pool hm q s) _)
  calc
    _ ≤ ∑ i ∈ s, (1+(digit q m i-1)) := sum_le_sum (fun _ _ => by omega)
    _ = _ := by simp [sum_add_distrib]

end AGrowth.Peak
end
end

/-! ## PeakCarry -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Peak

/-- The last clause excludes small positive multiples in the entire subset-sum set. -/
structure Valid (a : ℕ → ℕ) (q m : ℕ) : Prop where
  qp : 0 < q
  size : 0 < m
  pos : ∀ i < m, 0 < a i
  bound : ∀ i < m, a i ≤ 2*q*m
  inc : ∀ i j, i < j → j < m → a i < a j
  free : ∀ j < m, ∀ s : Finset ℕ, s ⊆ range j → ∑ i ∈ s, a i ≠ a j
  avoid : ∀ s : Finset ℕ, s ⊆ range m → ∀ k : ℕ, 0 < k → k ≤ m →
    ∑ i ∈ s, a i ≠ q*k

structure Added (a : ℕ → ℕ) (q m N : ℕ) : Prop extends Valid a q m where
  sizeN : modulus q m ^ 2 ≤ N
  formula : ∀ i, m ≤ i → i < N → a i = entry q m N i

variable {a : ℕ → ℕ} {q m N : ℕ}

lemma Valid.old_bound (h : Valid a q m) {s : Finset ℕ} (hs : s ⊆ range m) :
    ∑ i ∈ s, a i ≤ 2*q*m^2 := by
  have hsize : s.card ≤ m := (card_le_card hs).trans (card_range _).le
  calc
    _ ≤ ∑ _ ∈ s, 2*q*m := sum_le_sum fun i hi => h.bound i (mem_range.mp (hs hi))
    _ = s.card*(2*q*m) := by simp
    _ ≤ m*(2*q*m) := Nat.mul_le_mul_right _ hsize
    _ = _ := by ring

lemma Valid.old_le (h : Valid a q m) {i : ℕ} (hi : i < m) : a i < modulus q m :=
  lt_of_le_of_lt (h.bound _ hi) (lt_of_le_of_lt
    (by rw [pow_two,←mul_assoc]; exact Nat.le_mul_of_pos_right _ h.size) (old_small h.qp h.size))

namespace Added

variable (h : Added a q m N)

lemma dp (h : Added a q m N) : 0 < modulus q m := mp h.qp h.size
lemma np (h : Added a q m N) : 0 < N := lt_of_lt_of_le (by have := h.dp; positivity) h.sizeN

lemma increasing (h : Added a q m N) {i j : ℕ} (hij : i < j) (hj : j < N) : a i < a j := by
  rcases lt_or_ge j m with h1 | h1
  · exact h.inc _ _ hij h1
  rw [h.formula _ h1 hj]
  rcases lt_or_ge i m with h2|h2
  · exact (h.old_le h2).trans_le (enter h.qp h.size _ _)
  rw [h.formula _ h2 (hij.trans hj)]
  exact increases h.qp h.size h.sizeN h2 hij

lemma positive (h : Added a q m N) {i : ℕ} (hi : i < N) : 0 < a i := by
  rcases lt_or_ge i m with h1 | h1
  · exact h.pos _ h1
  rw [h.formula _ h1 hi]
  exact h.dp.trans_le (enter h.qp h.size _ _)

lemma bounded (h : Added a q m N) {i : ℕ} (hi : i < N) : a i ≤ 2*modulus q m*N := by
  rcases lt_or_ge i m with h1 | h1
  · exact (h.old_le h1).le.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_right _ h.np))
  rw [h.formula _ h1 hi]
  exact top h.qp h.size h.sizeN hi

/-- A sum of new terms which has size at most twice D*N contains few terms. -/
lemma count (h : Added a q m N) {Y : Finset ℕ}
    (hy : ∀ i ∈ Y, m ≤ i ∧ i < N) (ht : ∑ i ∈ Y, a i ≤ 2*modulus q m*N) :
    8*Y.card ≤ 3*modulus q m+8 := by
  let E := Y.filter (first q m)
  let F := Y.filter (fun i => ¬first q m i)
  have h1 : E ⊆ range (modulus q m/8+1) := by
    intro i hi
    have : 8*i < modulus q m := (mem_filter.mp hi).2
    exact mem_range.mpr (by omega)
  have he : E.card ≤ modulus q m/8+1 := (card_le_card h1).trans (card_range _).le
  have h2 : F.card*(8*N) ≤ 2*modulus q m*N := by
    calc
      _ = ∑ _i ∈ F, 8*N := by simp
      _ ≤ ∑ i ∈ F, a i := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hix,hn⟩ := mem_filter.mp hi
        rw [h.formula _ (hy _ hix).1 (hy _ hix).2]
        exact tail_lower h.qp h.size h.sizeN hn
      _ ≤ ∑ i ∈ Y, a i := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := ht
  rw [← mul_assoc] at h2
  have h3 := Nat.le_of_mul_le_mul_right h2 h.np
  have h4 : E.card+F.card = Y.card := card_filter_add_card_filter_not _
  omega

lemma decompose (h : Added a q m N) {Y : Finset ℕ}
    (hy : ∀ i ∈ Y, m ≤ i ∧ i < N) :
    ∑ i ∈ Y, a i =
      modulus q m*(∑ i ∈ Y, main q m N i) + ∑ i ∈ Y, digit q m i := by
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i hi => h.formula _ (hy i hi).1 (hy i hi).2)

lemma no_carry (h : Added a q m N) {X Y : Finset ℕ}
    (hx : X ⊆ range m) (hy : ∀ i ∈ Y, m ≤ i ∧ i < N)
    (ht : ∑ i ∈ Y, a i ≤ 2*modulus q m*N) :
    ∑ i ∈ X, a i + ∑ i ∈ Y, digit q m i < modulus q m := by
  have hl : 32768 ≤ modulus q m := mod_min h.qp h.size
  have he : modulus q m = 32768*q*m^2 := rfl
  have hc := h.count hy ht
  have ho := h.old_bound hx
  have hn := digit_budget h.size q Y
  nlinarith only [hl,he,hc,ho,hn]

end Added

lemma split_sum (a : ℕ → ℕ) (m : ℕ) {s : Finset ℕ} {t : ℕ} (hs : s ⊆ range t) :
    ∃ X Y : Finset ℕ, X ⊆ range m ∧ (∀ i ∈ Y, m ≤ i ∧ i < t) ∧
      ∑ i ∈ s, a i = ∑ i ∈ X, a i + ∑ i ∈ Y, a i := by
  refine ⟨s.filter (· < m),s.filter (fun i => ¬ i < m),fun i hi => mem_range.mpr
    (mem_filter.mp hi).2,fun i hi => ⟨Nat.le_of_not_gt (mem_filter.mp hi).2,
      mem_range.mp (hs (mem_filter.mp hi).1)⟩,?_⟩
  exact (sum_filter_add_sum_filter_not _ _ _).symm

lemma remainder_eq {D x y r t : ℕ} (hr : r < D) (ht : t < D)
    (he : D*x+r = D*y+t) : r = t := by
  have h1 := congrArg (· % D) he
  rwa [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt ht] at h1

end AGrowth.Peak
end
end

/-! ## PeakExtend -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Peak

variable {a : ℕ → ℕ} {q m N : ℕ}

lemma initial (h : a 0 = 1) : Valid a 2 1 := by
  refine ⟨by decide,one_pos,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [show i = 0 by omega,h]
    decide
  · intro i hi
    rw [show i = 0 by omega,h]
    decide
  · intro i j hi hj; omega
  · intro j hj s hs
    rw [show j = 0 by omega] at hs ⊢
    rw [range_zero,subset_empty] at hs
    simp [hs,h]
  intro s hs k hk _
  have hh : ∑ i ∈ s, a i ≤ 1 := by
    apply le_trans (sum_le_sum_of_subset hs)
    simp [h]
  omega

lemma just_one {i : ℕ} {Y : Finset ℕ} (hq : 0 < q)
    (hy : ∀ j ∈ Y, j < i) (he : ∑ j ∈ Y, digit q m j ≤ digit q m i) : Y.card ≤ 1 := by
  by_contra! hc
  have hcount : Y.card*(digit q m i+1) ≤ 2*digit q m i := by
    calc
      _ = ∑ _j ∈ Y, (digit q m i+1) := by simp
      _ ≤ ∑ j ∈ Y, 2*digit q m j := by
        exact sum_le_sum fun j hj => digit_pair hq (hy _ hj).le
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ he
  nlinarith only [hcount,Nat.mul_le_mul_right (digit q m i+1) (show 2 ≤ Y.card from hc)]

lemma Added.new_free (h : Added a q m N) {i : ℕ} (hi : m ≤ i) (ht : i < N)
    {s : Finset ℕ} (hs : s ⊆ range i) : ∑ j ∈ s, a j ≠ a i := by
  intro he
  obtain ⟨X,Y,hx,hy,hsum⟩ := split_sum a m hs
  have hy' : ∀ j ∈ Y, m ≤ j ∧ j < N := fun j hj =>
    ⟨(hy j hj).1,(hy j hj).2.trans ht⟩
  have hbound : ∑ j ∈ Y, a j ≤ 2*modulus q m*N :=
    (Nat.le_add_left _ (∑ j ∈ X, a j)).trans (hsum.ge.trans (he.le.trans (h.bounded ht)))
  have hsmall := h.no_carry hx hy' hbound
  have hrep : modulus q m*(∑ j ∈ Y, main q m N j) +
      (∑ j ∈ X, a j + ∑ j ∈ Y, digit q m j) =
      modulus q m*main q m N i + digit q m i := by
    rw [add_left_comm,← h.decompose hy',← hsum,he,h.formula _ hi ht,entry]
  have hres := remainder_eq hsmall (digit_upper h.qp h.size i) hrep
  have hcol : ∑ j ∈ Y, main q m N j = main q m N i := by
    rw [hres] at hrep
    exact Nat.eq_of_mul_eq_mul_left h.dp (Nat.add_right_cancel hrep)
  have hne : Y.Nonempty := by
    by_contra! hy0
    rw [hy0,sum_empty] at hcol
    exact (main_pos h.qp h.size N i).ne hcol
  have hsingle := just_one h.qp (fun j hj => (hy j hj).2)
    ((Nat.le_add_left _ _).trans hres.le)
  obtain ⟨j,hj⟩ := hne
  have hY : Y = {j} := by
    ext k
    exact ⟨fun hk => mem_singleton.mpr (card_le_one.mp hsingle _ hk _ hj),
      fun hk => (mem_singleton.mp hk).symm ▸ hj⟩
  rw [hY,sum_singleton] at hres hcol
  obtain ⟨k,hk,hkm,hv⟩ := digit_diff h.qp h.size h.sizeN (hy j hj).1 (hy j hj).2 hcol
  exact h.avoid X hx k hk hkm (by omega)

lemma Added.new_avoid (h : Added a q m N) {s : Finset ℕ}
    (hs : s ⊆ range N) {k : ℕ} (hk : 0 < k) (hkm : k ≤ N) :
    ∑ i ∈ s, a i ≠ modulus q m*k := by
  intro he
  obtain ⟨X,Y,hx,hy,hsum⟩ := split_sum a m hs
  have hbound : ∑ i ∈ Y, a i ≤ 2*modulus q m*N := by
    have h1 := Nat.mul_le_mul_left (modulus q m) hkm
    have h2 := Nat.zero_le (∑ i ∈ X, a i)
    nlinarith only [he,hsum,h1,h2,Nat.zero_le (modulus q m*N)]
  have hrep : modulus q m*(∑ i ∈ Y, main q m N i) +
      (∑ i ∈ X, a i + ∑ i ∈ Y, digit q m i) = modulus q m*k + 0 := by
    rw [add_left_comm,← h.decompose hy,← hsum,he,add_zero]
  have hc := remainder_eq (h.no_carry hx hy hbound) h.dp hrep
  rcases Y.eq_empty_or_nonempty with hy0 | ⟨i,hi⟩
  · rw [hy0, sum_empty, sum_empty] at hrep
    rw [hy0,sum_empty] at hc
    have := Nat.mul_pos h.dp hk
    omega
  have hv := single_le_sum (f := digit q m) (fun _ _ => Nat.zero_le _) hi
  have := digit_pos h.qp m i
  omega

theorem extend (h : Added a q m N) : Valid a (modulus q m) N := by
  refine ⟨h.dp,h.np,fun _ hi => h.positive hi,fun _ hi => h.bounded hi,
    fun _ _ hij hj => h.increasing hij hj,?_,fun _ hs _ hk hkm => h.new_avoid hs hk hkm⟩
  intro j hj s hs
  rcases lt_or_ge j m with h1 | h1
  · exact h.free _ h1 s hs
  exact h.new_free h1 hj hs

end AGrowth.Peak
end
end

/-! ## PeakStages -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Peak

variable {p : ℝ}

def state (p : ℝ) : ℕ → ℕ × ℕ
  | 0 => (2,1)
  | j+1 => let u := state p j
           let d := modulus u.1 u.2
           (d,finish p d)

def base (p : ℝ) (j : ℕ) := (state p j).1
def size (p : ℝ) (j : ℕ) := (state p j).2

lemma base_next (p : ℝ) (j : ℕ) : base p (j+1) = modulus (base p j) (size p j) := rfl
lemma size_next (p : ℝ) (j : ℕ) : size p (j+1) = finish p (base p (j+1)) := rfl

lemma positive (hp : rho ≤ p) (j : ℕ) : 0 < base p j ∧ 0 < size p j := by
  induction j with
  | zero => exact ⟨show 0 < 2 by decide,show 0 < 1 by decide⟩
  | succ j ih =>
    have h : 0 < base p (j+1) := mp ih.1 ih.2
    exact ⟨h,lt_of_lt_of_le (by positivity) (finish_min hp h)⟩

lemma small (hp : rho ≤ p) (j : ℕ) : (base p j:ℝ) ≤ 2*(size p j:ℝ)^(1/p) := by
  cases j with
  | zero => change (↑(2:ℕ):ℝ) ≤ 2*(↑(1:ℕ):ℝ)^(1/p); norm_num
  | succ j =>
    have h := finish_root hp (base p (j+1))
    rw [size_next]
    linarith only [h,Nat.cast_nonneg (α := ℝ) (base p (j+1))]

lemma growing (hp : rho ≤ p) : StrictMono (size p) := by
  apply strictMono_nat_of_lt_succ
  intro j
  obtain ⟨h1,h2⟩ := positive hp j
  have h3 := lower_mod h1 h2
  have h4 := mp h1 h2
  apply lt_of_lt_of_le _ (finish_min hp h4)
  exact lt_of_lt_of_le (show size p j < modulus (base p j) (size p j) by omega)
    (by simpa using Nat.pow_le_pow_right h4 (show 1 ≤ 2 by decide))

lemma available (hp : rho ≤ p) (i : ℕ) : ∃ j, i < size p (j+1) :=
  ⟨i,lt_of_lt_of_le (Nat.lt_succ_self i) ((growing hp).id_le _)⟩

def stage (hp : rho ≤ p) (i : ℕ) := Nat.find (available hp i)

lemma above (hp : rho ≤ p) (i : ℕ) : i < size p (stage hp i+1) :=
  Nat.find_spec (available hp i)

lemma below (hp : rho ≤ p) {i : ℕ} (hi : i ≠ 0) : size p (stage hp i) ≤ i := by
  cases h : stage hp i with
  | zero => change 1 ≤ i; omega
  | succ j => exact le_of_not_gt (Nat.find_min (available hp i)
      (show j < stage hp i by omega))

def value (hp : rho ≤ p) (i : ℕ) : ℕ :=
  if i = 0 then 1 else
    let j := stage hp i
    entry (base p j) (size p j) (size p (j+1)) i

lemma formula (hp : rho ≤ p) (j i : ℕ) (hi : size p j ≤ i) (ht : i < size p (j+1)) :
    value hp i = entry (base p j) (size p j) (size p (j+1)) i := by
  have h0 : 0 < i := (positive hp j).2.trans_le hi
  have hs : stage hp i = j := by
    apply le_antisymm (Nat.find_min' (available hp i) ht)
    by_contra! h
    exact not_lt.mpr hi ((above hp i).trans_le ((growing hp).monotone h))
  simp only [value, if_neg h0.ne',hs]

lemma valid (hp : rho ≤ p) (j : ℕ) : Valid (value hp) (base p j) (size p j) := by
  induction j with
  | zero => exact initial (by simp [value])
  | succ j ih =>
    exact extend (q := base p j) (m := size p j) ⟨ih,finish_min hp
      (mp ih.qp ih.size),formula hp j⟩

theorem standard (hp : rho ≤ p) : Standard (value hp) := by
  refine ⟨fun i j h => (valid hp (stage hp j+1)).inc i j h (above hp j),
    fun i => (valid hp (stage hp i+1)).pos i (above hp i),
    fun i => (valid hp (stage hp i+1)).free i (above hp i)⟩

theorem ceiling (hp : rho ≤ p) : PowerCeiling (value hp) p := by
  refine ⟨factor p,factor_pos p,fun i => ?_⟩
  by_cases hi : i = 0
  · simp only [hi,value,if_pos,Nat.cast_one,Nat.cast_zero,zero_add,Real.one_rpow,mul_one]
    unfold factor
    linarith only [show 0 < (8:ℝ)^p by positivity]
  obtain ⟨h1,h2⟩ := positive hp (stage hp i)
  simp only [value, if_neg hi]
  exact estimate hp h1 h2 (small hp _) (below hp hi)

theorem dips (hp : rho ≤ p) (M : ℕ) : ∃ i ≥ M,
    (value hp i:ℝ) ≤ 2*((i:ℝ)+1)^(1+1/p) := by
  let N := size p (M+1)
  have h : M+1 ≤ N := (growing hp).id_le _
  have hn : 0 < N := by omega
  refine ⟨N-1,by omega,?_⟩
  have hu : (value hp (N-1):ℝ) ≤ 2*(base p (M+1):ℝ)*N := by
    exact_mod_cast (valid hp (M+1)).bound (N-1) (show N-1 < N by omega)
  rw [show (↑(N-1:ℕ):ℝ)+1 = N by exact_mod_cast Nat.sub_add_cancel hn,
    Real.rpow_add (by positivity : (0:ℝ) < N),Real.rpow_one]
  have hr : (base p (M+1):ℝ) ≤ (N:ℝ)^(1/p) := finish_root hp _
  linarith only [hu,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) N)]

theorem critical_example (hp : rho ≤ p) :
    ∃ a, Standard a ∧ PowerCeiling a p ∧
      ∀ M : ℕ, ∃ i ≥ M, (a i:ℝ) ≤ 2*((i:ℝ)+1)^(1+1/p) :=
  ⟨value hp,standard hp,ceiling hp,dips hp⟩


end AGrowth.Peak
end
end

/-! ## EdgeDual -/
section
open Filter Finset Topology
noncomputable section
namespace AGrowth
open Blocks

variable {a : ℕ → ℕ} {b : ℕ → ℝ} {p : ℝ}

theorem slope_low (ha : ASeq a) (hl : Low a) {D : ℕ → ℝ}
    (hp : ∀ i, 0 < D i) (hm : Monotone D)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ i, (a i:ℝ) ≤ K*((i:ℝ)+1)*D i) :
    Summable (fun i => 1 / D i) := by
  let u := fun i => (a i:ℝ)
  have hu : Monotone u := fun _ _ hij => by unfold u; exact_mod_cast ha.1.monotone hij
  have he : Below a u := ⟨1,one_pos,by simp [u]⟩
  obtain ⟨s⟩ := Blocks.necessary (standard_iff.mpr ha) hu he hl
  exact s.prices hp hm h

theorem ratio_low (hb : ∀ i, 0 < b i)
    (hm : Monotone (fun i => b i / ((i:ℝ)+1)))
    (hc : Subcritical b) :
    (∃ a : ℕ → ℕ, Standard a ∧ Below a b) ↔
      Summable (fun i : ℕ => ((i:ℝ)+1) / b i) := by
  constructor
  · rintro ⟨a,ha,h⟩
    have ht := h.low hc
    obtain ⟨K,hK,h⟩ := h
    have hg : ∀ i, (a i:ℝ) ≤ K*((i:ℝ)+1)*(b i/((i:ℝ)+1)) := by
      intro i
      exact (h i).trans (le_of_eq (by field_simp))
    have hs := slope_low (standard_iff.mp ha) ht
      (fun i => div_pos (hb i) (show (0:ℝ) < (i:ℝ)+1 by positivity)) hm ⟨K,hK,hg⟩
    simpa [div_div_eq_mul_div] using hs
  intro hs
  obtain ⟨a,ha,ht⟩ := track_of_summable hb hm hs
  exact ⟨a,ha,ht.below hb⟩

lemma dual_width (ha : ASeq a) (hp : 2 < p) (he : PowerCeiling a p) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, (a i:ℝ) ≤ C*((i:ℝ)+1)*(a i:ℝ)^slopeExp p := by
  obtain ⟨K,hK,h⟩ := he
  obtain ⟨_,_,hid,_⟩ := conjugate_identity hp
  have hp' : 0 < p := by linarith
  have hpos (i : ℕ) : 0 < (a i:ℝ) := by exact_mod_cast ha.pos i
  refine ⟨K^(1/p),by positivity,fun i => ?_⟩
  have ht := Real.rpow_le_rpow (hpos i).le (h i) (show 0 ≤ 1/p by positivity)
  dsimp only at ht
  rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp'.ne',Real.rpow_one] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (Real.rpow_pos_of_pos (hpos i) _).le)
  rw [← Real.rpow_add (hpos i),hid,Real.rpow_one]

lemma dual_mono (ha : ASeq a) (hp : 2 < p) :
    Monotone (fun i => (a i:ℝ)^slopeExp p) := fun i j hij =>
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha.1.monotone hij)
    (conjugate_identity hp).1.le

theorem series_low (ha : ASeq a) (hl : Low a) (hp : 2 < p)
    (he : PowerCeiling a p) : Summable (fun i => 1 / (a i:ℝ) ^ slopeExp p) := by
  have hpos (i : ℕ) : 0 < (a i:ℝ) := by exact_mod_cast ha.pos i
  exact slope_low ha hl (fun i => Real.rpow_pos_of_pos (hpos i) _)
    (dual_mono ha hp) (dual_width ha hp he)

lemma law_of_series (ha : ASeq a) (hp : 2 < p)
    (hs : Summable (fun i => 1 / (a i:ℝ) ^ slopeExp p)) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ i : ℕ in atTop, B*((i:ℝ)+1)^dual p < (a i:ℝ) := by
  obtain ⟨hz,_,_,hid⟩ := conjugate_identity hp
  have hpos (i : ℕ) : 0 < (a i:ℝ) := by exact_mod_cast ha.pos i
  have hm : Antitone (fun i => 1/(a i:ℝ)^slopeExp p) := fun i _ h =>
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos (hpos i) _) (dual_mono ha hp h)
  have ht := vanish (fun i => (one_div_pos.mpr (Real.rpow_pos_of_pos (hpos i) _)).le) hm hs
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/B^slopeExp p by positivity))]
    with i hi
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (Real.rpow_pos_of_pos (hpos i) _)
    (by positivity),one_mul,mul_comm] at hi
  by_contra! hle
  have hr := Real.rpow_le_rpow (hpos i).le hle hz.le
  rw [Real.mul_rpow hB.le (by positivity),← Real.rpow_mul (by positivity),hid,Real.rpow_one] at hr
  exact hi.not_ge hr

theorem critical_law (ha : Standard a) (hl : Low a) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ i : ℕ in atTop, B*((i:ℝ)+1)^dual rho < (a i:ℝ) :=
  law_of_series (standard_iff.mp ha) rho_gt
    (series_low (standard_iff.mp ha) hl rho_gt hl.ceiling) B hB

theorem subcritical_law (ha : Standard a) (hp : 2 < p) (hu : p < rho)
    (he : PowerCeiling a p) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ i : ℕ in atTop, B*((i:ℝ)+1)^dual p < (a i:ℝ) :=
  law_of_series (standard_iff.mp ha) hp
    (series_low (standard_iff.mp ha) (Below.low he (subcritical_of_power hu)) hp he) B hB


end AGrowth
end
end

/-! ## EdgeCounter -/
section
open Filter Finset
noncomputable section
namespace AGrowth

variable {a : ℕ → ℕ} {p : ℝ}

lemma strict_jump (hp : 2 < p) : 1+1/p < dual p := by
  have hp' : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  unfold dual
  field_simp
  nlinarith

lemma power_dips_diverge (ha : Standard a) (hp : 2 < p)
    (h : ∀ M : ℕ, ∃ i ≥ M, (a i:ℝ) ≤ 2*((i:ℝ)+1)^(1+1/p)) :
    ¬ Summable (fun i => 1/(a i:ℝ)^slopeExp p) := by
  intro hs
  obtain ⟨M,hM⟩ := eventually_atTop.mp (law_of_series (standard_iff.mp ha) hp hs 2 (by norm_num))
  obtain ⟨i,hi,hv⟩ := h M
  exact (hM i hi).not_ge (hv.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by simp) (strict_jump hp).le) (by norm_num)))

/-- The critical example defeats even the increasing-slope series test.
Both the series criterion and the shortest-path criterion fail at the big-O endpoint. -/
theorem failure (hp : rho ≤ p) :
    ∃ b : ℕ → ℝ, (∀ i, 0 < b i) ∧ StrictMono b ∧
      Monotone (fun i => b i / ((i:ℝ)+1)) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, b i ≤ K*((i:ℝ)+1)^p) ∧
      (∃ a, Standard a ∧ Below a b) ∧
      ¬ Summable (fun i : ℕ => ((i:ℝ)+1)/b i) ∧
      ¬ ∃ C : ℝ, ∀ H, Blocks.value b H ≤ C := by
  have hp2 := rho_gt.trans_le hp
  obtain ⟨a,ha,he,hd⟩ := Peak.critical_example hp
  have hs := power_dips_diverge ha hp2 hd
  have ha' := standard_iff.mp ha
  let D := fun i => (a i:ℝ)^slopeExp p
  let b := fun i : ℕ => ((i:ℝ)+1)*D i
  have hdpos (i : ℕ) : (0:ℝ) < a i := by exact_mod_cast ha'.pos i
  have hpos (i : ℕ) : 0 < D i := Real.rpow_pos_of_pos (hdpos i) _
  have hb (i : ℕ) : 0 < b i := mul_pos (by positivity) (hpos i)
  have hdm : Monotone D := dual_mono ha' hp2
  have hm : StrictMono b := by
    intro i j h
    have hi : (i:ℝ)+1 < (j:ℝ)+1 := by exact_mod_cast Nat.succ_lt_succ h
    exact (mul_lt_mul_of_pos_right hi (hpos i)).trans_le
      (mul_le_mul_of_nonneg_left (hdm h.le) (by positivity))
  have hd' : (fun i => b i / ((i:ℝ)+1)) = D := by
    funext i
    dsimp only [b]
    field_simp
  have hratio : Monotone (fun i => b i / ((i:ℝ)+1)) := by rw [hd']; exact hdm
  have hdv : ¬ Summable (fun i : ℕ => ((i:ℝ)+1)/b i) := by
    intro h
    apply hs
    apply h.congr
    intro i
    change ((i:ℝ)+1)/(((i:ℝ)+1)*D i) = 1/D i
    field_simp
  refine ⟨b,hb,hm,hratio,?_,⟨a,ha,?_⟩,hdv,?_⟩
  · obtain ⟨K,hK,hk⟩ := he
    refine ⟨K^slopeExp p,by positivity,fun i => ?_⟩
    have h := Real.rpow_le_rpow (hdpos i).le (hk i) (conjugate_identity hp2).1.le
    dsimp only at h
    have hp' := rho_pos.trans_le hp
    have he' : p*slopeExp p = p-1 := by
      unfold slopeExp
      field_simp
    rw [Real.mul_rpow hK.le (by positivity),←Real.rpow_mul (by positivity),he'] at h
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (i:ℝ)+1)).trans
    rw [mul_left_comm]
    conv_lhs => rhs; lhs; rw [← Real.rpow_one ((i:ℝ)+1)]
    rw [←Real.rpow_add (by positivity),show 1+(p-1) = p by ring]
  · obtain ⟨C,hC,h⟩ := dual_width ha' hp2 he
    exact ⟨C,hC,fun i => by simpa only [mul_assoc,b,D] using h i⟩
  intro h
  obtain ⟨q⟩ := (Blocks.path_iff hb).mp ((Blocks.finite_iff hb).mpr (Blocks.value_iff.mp h))
  exact hdv (q.ratio hb hratio)

end AGrowth
end
end

/-! ## SparseJump -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

/-- Disjoint windows with space for the memory left by the preceding jump. -/
structure Windows where
  u : ℕ → ℕ
  v : ℕ → ℕ
  jump : ∀ k, u k < v k
  apart : ∀ k, 2*v k ≤ u (k+1)

namespace Windows
variable (w : Windows)

lemma um : StrictMono w.u := by
  apply strictMono_nat_of_lt_succ
  intro k
  have := w.jump k
  have := w.apart k
  omega

lemma vm : StrictMono w.v := by
  apply strictMono_nat_of_lt_succ
  intro k
  have := w.jump (k+1)
  have := w.apart k
  omega

def walk : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 => let y := walk j
           if y.1 = w.u y.2 then (w.v y.2,y.2+1) else (y.1+1,y.2)

def e (j : ℕ) := (w.walk j).1
def k (j : ℕ) := (w.walk j).2
def f (j : ℕ) := decide (w.e j = w.u (w.k j))

lemma marked {j : ℕ} (h : w.e j = w.u (w.k j)) :
    w.e (j+1) = w.v (w.k j) ∧ w.k (j+1) = w.k j+1 ∧ w.f j = true := by
  have hh : (w.walk j).1 = w.u (w.walk j).2 := h
  simp [e,k,walk,f,hh]

lemma ordinary {j : ℕ} (h : w.e j ≠ w.u (w.k j)) :
    w.e (j+1) = w.e j+1 ∧ w.k (j+1) = w.k j ∧ w.f j = false := by
  have hh : (w.walk j).1 ≠ w.u (w.walk j).2 := h
  simp [e,k,walk,hh,f]

lemma inc : StrictMono w.e := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases h : w.e j = w.u (w.k j)
  · rw [(w.marked h).1,h]
    exact w.jump _
  rw [(w.ordinary h).1]
  omega

lemma before (j : ℕ) : w.e j ≤ w.u (w.k j) ∧ ∀ l < w.k j, w.v l ≤ w.e j := by
  induction j with
  | zero => exact ⟨Nat.zero_le _,fun l h => absurd h (Nat.not_lt_zero l)⟩
  | succ j ih =>
    by_cases h : w.e j = w.u (w.k j)
    · obtain ⟨he,hk,_⟩ := w.marked h
      rw [he,hk]
      have := w.apart (w.k j)
      exact ⟨by omega,fun _ hl => w.vm.monotone (Nat.le_of_lt_succ hl)⟩
    obtain ⟨he,hk,_⟩ := w.ordinary h
    rw [he,hk]
    exact ⟨by omega,fun l hl => (ih.2 l hl).trans (Nat.le_succ _)⟩

lemma memory (j : ℕ) : stored w.e w.f j ≤ grid (w.u (w.k j)) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [stored]
    by_cases h : w.e j = w.u (w.k j)
    · obtain ⟨he,hk,hf⟩ := w.marked h
      rw [hf,if_pos rfl,he,hk,pow_two,←combine,←two_mul]
      exact gm.monotone (w.apart _)
    obtain ⟨_,hk,hf⟩ := w.ordinary h
    simpa only [hf,Bool.false_eq_true,if_false,hk] using ih

lemma future (n : ℕ) : ∃ i, n < grid (w.v i) :=
  ((gm.comp w.vm).tendsto_atTop.eventually (eventually_gt_atTop n)).exists

def next (n : ℕ) := Nat.find (w.future n)
lemma next_inside (n : ℕ) : n < grid (w.v (w.next n)) := Nat.find_spec (w.future n)
lemma next_mono : Monotone w.next := fun _ _ h =>
  Nat.find_min' _ (h.trans_lt (w.next_inside _))

lemma next_e (j : ℕ) : w.next (grid (w.e j)) = w.k j := by
  apply le_antisymm (Nat.find_min' (w.future (grid (w.e j))) (gm ((w.before j).1.trans_lt (w.jump _))))
  by_contra! hh
  exact (w.next_inside (grid (w.e j))).not_ge (gm.monotone ((w.before j).2 _ hh))

def bound (p : ℝ) (i : ℕ) : ℝ :=
  min (((i:ℝ)+1)^p) ((grid (w.u (w.next (i+1))):ℝ)^p)

lemma pos (p : ℝ) (i : ℕ) : 0 < w.bound p i := by
  have := gp (w.u (w.next (i+1)))
  unfold bound
  positivity

lemma mono {p : ℝ} (hp : 0 < p) : Monotone (w.bound p) := by
  intro i j hij
  apply min_le_min
  · exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hij) hp.le
  exact Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (gm.monotone (w.um.monotone (w.next_mono (Nat.succ_le_succ hij))))) hp.le

lemma exact_start {p : ℝ} (hp : 0 < p) (j : ℕ) :
    w.bound p (grid (w.e j)-1) = (grid (w.e j):ℝ)^p := by
  rw [bound,Nat.sub_add_cancel (gp _),w.next_e,
    show (↑(grid (w.e j)-1:ℕ):ℝ)+1 = grid (w.e j) by exact_mod_cast Nat.sub_add_cancel (gp _)]
  exact min_eq_left (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (gm.monotone (w.before j).1)) hp.le)

lemma cap (p : ℝ) (hp : 0 < p) {i j : ℕ} (hi : i+1 < grid (w.v j)) :
    w.bound p i ≤ (grid (w.u j):ℝ)^p :=
  (min_le_right _ _).trans (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (gm.monotone (w.um.monotone (Nat.find_min' _ hi)))) hp.le)

end Windows
end AGrowth.Blocks
end
end

/-! ## SparsePrice -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

variable {p : ℝ}

def regularFee (p : ℝ) (i : ℕ) := (grid i:ℝ)^2/(grid i:ℝ)^p

lemma reg_sum (hp : 2 < p) : Summable (regularFee p) := by
  have hh : (128:ℝ)^((2:ℝ)-p) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 128)
      (show (2:ℝ)-p < 0 by linarith)
  apply (summable_geometric_of_lt_one (by positivity) hh).congr
  intro n
  have hg : (0:ℝ) < grid n := by exact_mod_cast gp n
  change ((128:ℝ)^((2:ℝ)-p))^n = _
  rw [regularFee,←Real.rpow_two,←Real.rpow_sub hg,grid,Nat.cast_pow,Nat.cast_ofNat,
    ←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 128),
    ←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 128),mul_comm]

namespace Windows

variable (w : Windows)

def rate (p : ℝ) (k : ℕ) := (grid (w.v k):ℝ)/(grid (w.u k):ℝ)^(p-1)
def fee (p : ℝ) (j : ℕ) := if w.e j = w.u (w.k j) then w.rate p (w.k j) else 0

lemma fees (hs : Summable (w.rate p)) : Summable (w.fee p) := by
  apply summable_of_sum_range_le (c := ∑' k, w.rate p k)
    (fun i => by unfold fee rate; split_ifs <;> positivity)
  intro n
  have h : (∑ j ∈ range n, w.fee p j) = ∑ l ∈ range (w.k n), w.rate p l := by
    induction n with
    | zero => rw [show w.k 0 = 0 by rfl]; simp
    | succ j ih =>
      rw [sum_range_succ,ih,fee]
      by_cases h : w.e j = w.u (w.k j)
      · rw [if_pos h,(w.marked h).2.1,sum_range_succ]
      rw [if_neg h,(w.ordinary h).2.1,add_zero]
  rw [h]
  exact hs.sum_le_tsum _ (fun _ _ => by unfold rate; positivity)

lemma paid (hp : 2 < p) (j : ℕ) :
    cost (w.bound p) w.e w.f j ≤ 2 * w.fee p j + 16512 * regularFee p (w.e j) := by
  rw [cost_eq,w.exact_start (by linarith : 0 < p) j,fee,due]
  by_cases h : w.e j = w.u (w.k j)
  · obtain ⟨he,_,hf⟩ := w.marked h
    rw [if_pos h,hf,if_pos rfl,he,h]
    apply le_add_of_le_of_nonneg _ (by unfold regularFee; positivity)
    have h1 : (stored w.e w.f j:ℝ) ≤ grid (w.u (w.k j)) := by exact_mod_cast w.memory j
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (grid (w.v (w.k j))))
    have hg : (0:ℝ) < grid (w.u (w.k j)) := by exact_mod_cast gp _
    rw [rate, Real.rpow_sub_one hg.ne', div_div_eq_mul_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [h2]) (by positivity)
  obtain ⟨he,_,hf⟩ := w.ordinary h
  rw [if_neg h,hf,if_neg Bool.false_ne_true,he,step,Nat.cast_mul,Nat.cast_ofNat,regularFee]
  exact le_of_eq (by ring)

theorem path (hp : 2 < p) (hs : Summable (w.rate p)) : Path (w.bound p) := by
  refine ⟨w.e,w.f,w.inc,?_⟩
  exact Summable.of_nonneg_of_le (fun i => (cost_pos (w.pos p) w.e w.f i).le)
    (w.paid hp) (((w.fees hs).mul_left 2).add
      (((reg_sum hp).comp_injective w.inc.injective).mul_left 16512))

end Windows
end AGrowth.Blocks
end
end

/-! ## SparseCuts -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

/-- Set the right edge just beyond m and take the last affordable left edge. -/
lemma find_cut {m : ℕ} (hm : 0 < m) (x : ℝ) (t : ℝ) :
    ∃ u : ℕ, grid u ≤ m ∧ (grid u:ℝ)^x ≤ max (m:ℝ) t ∧
      ∀ j, grid j ≤ m → (grid j:ℝ)^x ≤ max (m:ℝ) t → j ≤ u := by
  classical
  let J := (range (low m+1)).filter
    (fun j => grid j ≤ m ∧ (grid j:ℝ)^x ≤ max (m:ℝ) t)
  have hne : J.Nonempty := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _),hm,?_⟩⟩
    simpa [grid] using h1.trans (le_max_left (m:ℝ) t)
  let u := J.max' hne
  have hh := (mem_filter.mp (max'_mem J hne)).2
  refine ⟨u,hh.1,hh.2,fun j hj h => le_max' J j (mem_filter.mpr ⟨?_,hj,h⟩)⟩
  rw [mem_range,Nat.lt_succ_iff]
  exact (low_grid j).ge.trans (low_mono hj)

def Apart (m : ℕ → ℕ) : Prop :=
  (∀ j, 0 < m j) ∧ ∀ j, (128*m j)^3 ≤ m (j+1)

variable {p : ℝ} {m : ℕ → ℕ} {t : ℕ → ℝ}

lemma Apart.double (h : Apart m) (j : ℕ) : 2*m j ≤ m (j+1) := by
  have hp := h.1 j
  apply le_trans _ (h.2 j)
  exact le_trans (Nat.mul_le_mul_right _ (show 2 ≤ 128 by decide))
    (by simpa using Nat.pow_le_pow_right (show 0 < 128*m j by positivity) (by decide : 1 ≤ 3))

lemma Apart.inc (h : Apart m) : StrictMono m := by
  apply strictMono_nat_of_lt_succ
  intro j
  have := h.double j
  have := h.1 j
  omega

lemma short_power {r : ℕ} (hr : 0 < r) (hp : p ≤ 5/2) :
    (↑(r^2:ℕ):ℝ)^(p-1) ≤ (↑(r^3:ℕ):ℝ) := by
  push_cast
  rw [←Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ r),
      ←Real.rpow_natCast (r:ℝ) 3]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
  push_cast
  linarith

def Room (p : ℝ) (m : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  (∀ j, 0 < m j) ∧ ∀ j, (128*m j)^2 ≤ m (j+1) ∧
    (↑((128*m j)^2:ℕ):ℝ)^(p-1) ≤ max (m (j+1):ℝ) (t (j+1))

lemma Room.inc (h : Room p m t) : StrictMono m := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hp := h.1 j
  have hh : 128*m j ≤ (128*m j)^2 := by
    simpa using Nat.pow_le_pow_right (show 0 < 128*m j by positivity) (by decide : 1 ≤ 2)
  apply lt_of_lt_of_le _ (h.2 j).1
  omega

lemma Apart.room (h : Apart m) (hu : p ≤ 5/2) (t : ℕ → ℝ) : Room p m t := by
  refine ⟨h.1,fun j => ?_⟩
  have hp := h.1 j
  have hr : 0 < 128*m j := by positivity
  exact ⟨(Nat.pow_le_pow_right hr (by decide : 2 ≤ 3)).trans (h.2 j),
    (short_power hr hu).trans ((Nat.cast_le.mpr (h.2 j)).trans (le_max_left _ _))⟩

lemma cut_window (hp : 2 < p) (hm : Room p m t) :
    ∃ w : Windows, ∀ j, m j < grid (w.v j) ∧ grid (w.v j) ≤ 128*m j ∧
      (grid (w.u j):ℝ)^(p-1) ≤ max (m j:ℝ) (t j) ∧
      (w.v j = w.u j+1 ∨ t j ≤ (grid (w.u j+1):ℝ)^(p-1)) := by
  choose u h1 h2 h3 using fun j => find_cut (hm.1 j) (p-1) (t j)
  let v := fun j => low (m j)+1
  have h4 (j : ℕ) : m j < grid (v j) := by rw [show v j = low (m j)+1 by rfl,step]; exact low_gt _
  have h5 (j : ℕ) : grid (v j) ≤ 128*m j := by
    rw [show v j = low (m j)+1 by rfl,step]
    exact Nat.mul_le_mul_left _ (low_ge (hm.1 _))
  have h6 (j : ℕ) : u j < v j := gm.lt_iff_lt.mp ((h1 j).trans_lt (h4 j))
  have h7 (j : ℕ) : 2*v j ≤ u (j+1) := by
    have hl := Nat.pow_le_pow_left (h5 j) 2
    have he : grid (2*v j) = grid (v j)^2 := by rw [two_mul,combine,pow_two]
    apply h3
    · rw [he]
      exact hl.trans (hm.2 j).1
    rw [he]
    exact (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hl)
      (show 0 ≤ p-1 by linarith)).trans (hm.2 j).2
  refine ⟨⟨u,v,h6,h7⟩,fun j => ⟨h4 j,h5 j,h2 j,?_⟩⟩
  change v j = u j+1 ∨ t j ≤ (grid (u j+1):ℝ)^(p-1)
  rcases (show u j+1 ≤ v j from h6 j).eq_or_lt with h|h
  · exact Or.inl h.symm
  right
  by_contra! hl
  have hi : grid (u j+1) ≤ m j := (gm.monotone
    (show u j+1 ≤ low (m j) from Nat.le_of_lt_succ h)).trans (low_ge (hm.1 _))
  exact Nat.not_succ_le_self _ (h3 j _ hi (hl.le.trans (le_max_right _ _)))

end AGrowth.Blocks
end
end

/-! ## SparseBudget -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

variable {m : ℕ → ℕ} {p : ℝ} {t : ℕ → ℝ}

/-- Upper-bound construction for arbitrary target prices. -/
theorem sparse_path (hp : 2 < p)
    (hm : Room p m t) (ht : ∀ k, 0 < t k)
    (hs : Summable (fun j => (m j:ℝ) / t j)) :
    ∃ w : Windows, Path (w.bound p) ∧
      ∀ j, m j < grid (w.v j) ∧
      (grid (w.u j):ℝ)^(p-1) ≤ max (m j:ℝ) (t j) := by
  obtain ⟨w,h⟩ := cut_window hp hm
  refine ⟨w,w.path hp ?_,fun j => ⟨(h j).1,(h j).2.2.1⟩⟩
  apply Summable.of_nonneg_of_le (fun _ => by unfold Windows.rate; positivity) _
    ((((reg_sum hp).comp_injective w.um.injective).mul_left 128).add
    (hs.mul_left ((128:ℝ)*128^(p-1))))
  intro j
  have hg : (0:ℝ) < grid (w.u j) := by exact_mod_cast gp _
  have htj := ht j
  change w.rate p j ≤ 128 * regularFee p (w.u j) + 128*(128:ℝ)^(p-1)*((m j:ℝ)/t j)
  rcases (h j).2.2.2 with he|he
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [Windows.rate,he,step,Nat.cast_mul,Nat.cast_ofNat,Real.rpow_sub_one hg.ne',
      div_div_eq_mul_div,regularFee]
    exact le_of_eq (by ring)
  apply le_add_of_nonneg_of_le (by unfold regularFee; positivity)
  rw [step,Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hg.le] at he
  rw [Windows.rate,←mul_div_assoc,div_le_div_iff₀ (by positivity) htj]
  have hsize : (grid (w.v j):ℝ) ≤ 128*(m j:ℝ) := by exact_mod_cast (h j).2.1
  exact (mul_le_mul hsize he htj.le (by positivity)).trans (le_of_eq (by ring))

lemma sampled_series (hm : Apart m) (ht : ∀ i, 0 ≤ t i) (ha : Antitone t)
    (hs : Summable t) : Summable (fun j => (m j:ℝ)*t (m j-1)) := by
  have hp (j l : ℕ) (hl : 2*l ≤ m j) :
      (m j:ℝ)*t (m j-1) ≤ 2 * ∑ i ∈ Ico l (m j), t i := by
    have hsize : (m j:ℝ) ≤ 2*((Ico l (m j)).card:ℝ) := by
      exact_mod_cast (show m j ≤ 2*(Ico l (m j)).card by rw [Nat.card_Ico]; omega)
    have hh : (Ico l (m j)).card * t (m j-1) ≤ ∑ i ∈ Ico l (m j), t i := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum fun i hi => ha (by have := (mem_Ico.mp hi).2; omega)
    linarith only [hh,mul_le_mul_of_nonneg_right hsize (ht (m j-1))]
  have he (n : ℕ) : (∑ j ∈ range (n+1), (m j:ℝ)*t (m j-1)) ≤
      2*∑ i ∈ range (m n), t i := by
    induction n with
    | zero =>
      simpa using hp 0 0 (by omega)
    | succ n ih =>
      rw [sum_range_succ,←sum_range_add_sum_Ico _ (hm.inc.monotone (Nat.le_succ n))]
      linarith only [ih,hp (n+1) (m n) (hm.double n)]
  apply summable_of_sum_range_le (c := 2*∑' i,t i)
    (fun j => mul_nonneg (Nat.cast_nonneg _) (ht _))
  intro n
  cases n with
  | zero => rw [sum_range_zero]; exact mul_nonneg (by norm_num) (tsum_nonneg ht)
  | succ n => exact (he n).trans (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ (fun i _ => ht i)) (by norm_num))

end AGrowth.Blocks
end
end

/-! ## EdgeSlack -/
section
open Filter Finset Topology
noncomputable section
namespace AGrowth.Blocks

lemma small_divisor {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (hs : Summable w) :
    ∃ g : ℕ → ℝ, (∀ i, 0 < g i) ∧ Tendsto g atTop (𝓝 0) ∧
      Summable (fun i => w i / g i) := by
  let r := fun j => (∑' i, w i) - ∑ i ∈ range j, w i
  have hr (j : ℕ) : 0 < r j := by
    have hh := hs.sum_le_tsum (range (j+1)) (fun i _ => (hw i).le)
    rw [sum_range_succ] at hh
    unfold r
    linarith only [hh,hw j]
  have he (j : ℕ) : r (j+1) = r j - w j := by unfold r; rw [sum_range_succ]; ring
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' i, w i)).sub hs.hasSum.tendsto_sum_nat
  let g := fun j => Real.sqrt (r j)
  have hg (j : ℕ) : 0 < g j := Real.sqrt_pos.mpr (hr j)
  refine ⟨g,hg,by simpa only [Real.sqrt_zero] using ht.sqrt,?_⟩
  have hstep (j : ℕ) : w j / g j ≤ 2*g j - 2*g (j+1) := by
    apply (div_le_iff₀ (hg j)).mpr
    have h1 : (g j)^2 = r j := Real.sq_sqrt (hr j).le
    have h2 : (g (j+1))^2 = r j - w j := (Real.sq_sqrt (hr (j+1)).le).trans (he j)
    nlinarith only [h1,h2,sq_nonneg (g j - g (j+1))]
  apply summable_of_sum_range_le (c := 2*g 0) (fun i => div_nonneg (hw i).le (hg i).le)
  intro n
  have h : (∑ j ∈ range n, w j / g j) ≤ 2*g 0 - 2*g n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih,hstep n]
  linarith only [h,hg n]

def Smaller (d b : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ i in atTop, C*d i ≤ b i

lemma interpolate {b g : ℕ → ℝ} {s : ℕ → ℕ} (hb : ∀ i, 0 < b i) (hm : Monotone b)
    (hu : Tendsto b atTop atTop) (hg : ∀ i, 0 < g i) (ht : Tendsto g atTop (𝓝 0))
    (h : ∀ j, j ≤ s j) :
    ∃ d, (∀ i, 0 < d i) ∧ Monotone d ∧ Smaller d b ∧ ∀ j, b (s j)*g j ≤ d (s j) := by
  let z := fun j => b (s j)*g j
  let f := fun i j => if s j ≤ i then z j else 0
  have hne (i : ℕ) := nonempty_range_iff.mpr (Nat.succ_ne_zero i)
  let d := fun i => max (b 0) ((range (i+1)).sup' (hne i) (f i))
  refine ⟨d,fun i => (hb 0).trans_le (le_max_left _ _),?_,?_,?_⟩
  · intro i k hik
    apply max_le_max le_rfl
    apply sup'_le
    intro j hj
    have hjk : j ∈ range (k+1) := range_mono (Nat.succ_le_succ hik) hj
    refine le_trans ?_ (le_sup' (f k) hjk)
    have hpos := mul_pos (hb (s j)) (hg j)
    unfold f z
    split_ifs <;> first | omega | exact le_rfl | exact hpos.le
  · intro C hC
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (ht.eventually (gt_mem_nhds (show 0 < 1/C by positivity)))
    have hfin : ∀ᶠ i in atTop, ∀ j ∈ range N, C*z j ≤ b i := by
      rw [eventually_all_finset]
      exact fun j _ => hu.eventually (eventually_ge_atTop _)
    filter_upwards [hfin,hu.eventually (eventually_ge_atTop (C*b 0))] with i hi hi'
    unfold d
    rw [mul_max_of_nonneg _ _ hC.le]
    apply max_le hi'
    obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' (hne i) (f i)
    rw [hj]
    unfold f
    split_ifs with hs
    · rcases lt_or_ge j N with hj'|hj'
      · exact hi j (mem_range.mpr hj')
      have hh : g j*C ≤ 1 := ((lt_div_iff₀ hC).mp (hN j hj')).le
      unfold z
      exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hh (hb (s j)).le] :
        C*(b (s j)*g j) ≤ b (s j)) (hm hs)
    simpa using (hb i).le
  intro j
  have hj : j ∈ range (s j+1) := mem_range.mpr (Nat.lt_succ_of_le (h j))
  refine le_trans ?_ (le_max_right _ _)
  exact (show z j ≤ f (s j) j by simp [f]).trans (le_sup' (f (s j)) hj)

end AGrowth.Blocks
end
end

/-! ## EdgeMargin -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

variable {a : ℕ → ℕ} {b : ℕ → ℝ}

def Beats (a : ℕ → ℕ) (b : ℕ → ℝ) := Smaller (fun i => (a i:ℝ)) b

lemma growth (ha : Standard a) (he : Below a b) : Tendsto b atTop atTop := by
  obtain ⟨K,hK,h⟩ := he
  apply tendsto_atTop.mpr
  intro C
  obtain ⟨n,hn⟩ := exists_nat_gt (K*C)
  filter_upwards [eventually_ge_atTop n] with i hi
  have hle : (n:ℝ) ≤ a i := by exact_mod_cast hi.trans (ha.1.id_le i)
  exact le_of_mul_le_mul_left (hn.le.trans (hle.trans (h i))) hK

lemma Path.reduce (hb : ∀ i, 0 < b i) (hm : Monotone b) (p : Path b) :
    ∃ d, (∀ i, 0 < d i) ∧ Monotone d ∧ Smaller d b ∧ Path d := by
  obtain ⟨a,ha,he⟩ := sufficient hb hm ((path_iff hb).mp p)
  obtain ⟨e,f,hi,hs⟩ := p
  obtain ⟨g,hg,ht,hu⟩ := small_divisor (cost_pos hb e f) hs
  let s := fun j => grid (e j)-1
  have hsi (j : ℕ) : j ≤ s j := by
    have h : StrictMono s := by
      intro i k hik
      have h1 := gm (hi hik)
      have h2 := gp (e i)
      unfold s
      omega
    exact h.id_le j
  obtain ⟨d,hd,hdm,hd',hf⟩ := interpolate hb hm (growth ha he) hg ht hsi
  refine ⟨d,hd,hdm,hd',e,f,hi,?_⟩
  apply Summable.of_nonneg_of_le (fun i => (cost_pos hd _ _ i).le) _ hu
  intro j
  rw [cost_eq,cost_eq,div_div]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (hb _) (hg j)) (hf j)

theorem beats_of_path (hb : ∀ i, 0 < b i) (hm : Monotone b) (p : Path b) :
    ∃ a, Standard a ∧ Beats a b := by
  obtain ⟨d,hd,hdm,hsm,hp⟩ := p.reduce hb hm
  obtain ⟨a,ha,C,hC,h⟩ := sufficient hd hdm ((path_iff hd).mp hp)
  refine ⟨a,ha,fun B hB => ?_⟩
  filter_upwards [hsm (B*C) (by positivity)] with i hi
  exact (mul_le_mul_of_nonneg_left (h i) hB.le).trans (by rwa [←mul_assoc])

lemma Beats.below (h : Beats a b) (ha : Standard a) (hb : ∀ i, 0 < b i) (hm : Monotone b) :
    Below a b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h 1 one_pos)
  have hb0 := hb 0
  let K := 1+(a N:ℝ)/b 0
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,zero_lt_one.trans_le hK,fun i => ?_⟩
  rcases le_total N i with hi | hi
  · have hh := hN i hi
    rw [one_mul] at hh
    exact hh.trans (le_mul_of_one_le_left (hb _).le hK)
  have hh : (a i:ℝ) ≤ a N := by exact_mod_cast ha.1.monotone hi
  apply hh.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm (Nat.zero_le i)) (zero_le_one.trans hK))
  unfold K
  rw [add_mul,div_mul_cancel₀ _ hb0.ne']
  linarith

/-- The same finite test detects o(b) all the way through the big-O endpoint. -/
theorem margin_test (hb : ∀ i, 0 < b i) (hm : Monotone b)
    (hc : ∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, b i ≤ K*((i:ℝ)+1)^rho) :
    (∃ a, Standard a ∧ ∀ C : ℝ, 0 < C → ∀ᶠ i in atTop, C*(a i:ℝ) ≤ b i) ↔
    ∃ C : ℝ, ∀ H, value b H ≤ C := by
  refine Iff.trans (b := Path b) ⟨?_, beats_of_path hb hm⟩ ((finite_iff hb).trans value_iff.symm)
  rintro ⟨a,ha,h⟩
  obtain ⟨K,hK,hk⟩ := hc
  have hl : Low a := by
    intro B hB
    filter_upwards [h (K*B) (by positivity)] with i hi
    exact le_of_mul_le_mul_left (by rw [←mul_assoc]; exact hi.trans (hk i)) hK
  have he : Below a b := Beats.below h ha hb hm
  obtain ⟨u,hu,hau,θ,hi,hs⟩ := Edge.extract_rotation (standard_iff.mp ha) hl
  obtain ⟨s⟩ := signals_low hau (hu.low hl) hi hs
  exact (path_iff hb).mpr (lift_plan (s.plan hau.1 hs) hu he hm)

end AGrowth.Blocks
end
end

/-! ## SparseTest -/
section
open Filter Finset Topology
noncomputable section
namespace AGrowth.Blocks

variable {p : ℝ} {m a : ℕ → ℕ} {d : ℕ → ℝ}

lemma exponent_cancel (hp : 2 < p) : p*slopeExp p = p-1 := by
  have : 0 < p := by linarith
  unfold slopeExp
  field_simp

theorem sparse_beats (hp : 2 < p)
    (hm : Room p m (fun j => (d j)^slopeExp p))
    (hd : ∀ k, 0 < d k)
    (hs : Summable (fun j => (m j:ℝ) / (d j)^slopeExp p)) :
    ∃ a, Standard a ∧ Beats a (fun i => ((i:ℝ)+1)^p) ∧
      Smaller (fun j => (a (m j-1):ℝ)) d := by
  have hp' : 0 < p := by linarith
  have hz := (conjugate_identity hp).1
  have ht (k : ℕ) := Real.rpow_pos_of_pos (hd k) (slopeExp p)
  obtain ⟨w,hpath,h⟩ := sparse_path hp hm ht hs
  obtain ⟨a,ha,he⟩ := beats_of_path (w.pos p) (w.mono hp') hpath
  refine ⟨a,ha,fun C hC => ?_,fun C hC => ?_⟩
  · filter_upwards [he C hC] with i hi
    exact hi.trans (min_le_left _ _)
  have htop : Tendsto (fun j => m j - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [hm.inc.tendsto_atTop.eventually (eventually_ge_atTop (N+1))] with j hj
    omega
  filter_upwards [htop.eventually (he C hC),
    hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with j hj hh
  have hle : (m j:ℝ) ≤ (d j)^slopeExp p := (div_lt_one (ht j) |>.mp hh).le
  have hd' := (h j).2
  rw [max_eq_right hle] at hd'
  have hcap := w.cap p hp' (i := m j-1) (j := j) (by rw [Nat.sub_add_cancel (hm.1 j)]; exact (h j).1)
  apply (hj.trans hcap).trans
  apply (Real.rpow_le_rpow_iff (by positivity) (hd j).le hz).mp
  rw [←Real.rpow_mul (by positivity),exponent_cancel hp]
  exact hd'

theorem sparse_necessary (hp : 2 < p) (hm : Apart m) (hd : ∀ k, 0 < d k)
    (ha : Standard a) (hl : Low a) (he : PowerCeiling a p)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, (a (m j-1):ℝ) ≤ C*d j) :
    Summable (fun j => (m j:ℝ) / (d j)^slopeExp p) := by
  have ha' := standard_iff.mp ha
  have hz := (conjugate_identity hp).1
  have hpos (i : ℕ) : 0 < (a i:ℝ) := by exact_mod_cast ha'.pos i
  have hpw (i : ℕ) := Real.rpow_pos_of_pos (hpos i) (slopeExp p)
  have hat : Antitone (fun i => 1/(a i:ℝ)^slopeExp p) := fun i _ hij =>
    one_div_le_one_div_of_le (hpw i) (dual_mono ha' hp hij)
  have hs := sampled_series hm (fun i => (one_div_pos.mpr (hpw i)).le) hat
    (series_low ha' hl hp he)
  obtain ⟨C,hC,h⟩ := h
  apply (hs.mul_left (C^slopeExp p)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with j hj
  have ht := Real.rpow_pos_of_pos (hd j) (slopeExp p)
  have hr := Real.rpow_le_rpow (hpos _).le hj hz.le
  rw [Real.mul_rpow hC.le (hd j).le] at hr
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change (m j:ℝ)/(d j)^slopeExp p ≤ C^slopeExp p*((m j:ℝ)*(1/(a (m j-1):ℝ)^slopeExp p))
  rw [mul_one_div,← mul_div_assoc,div_le_div_iff₀ ht (hpw _)]
  exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (m j))).trans
    (le_of_eq (by ring))

/-- Exact test at prescribed, sufficiently separated indices, including the
little-o endpoint. The m_j are positive counts, so the target term is a (m_j-1). -/
theorem sparse_test (hp : 2 < p) (hu : p ≤ rho) (hm : Apart m)
    (hd : ∀ k, 0 < d k) :
    (∃ a, Standard a ∧ Beats a (fun i => ((i:ℝ)+1)^p) ∧
      Smaller (fun j => (a (m j-1):ℝ)) d) ↔
    Summable (fun j => (m j:ℝ) / (d j)^slopeExp p) := by
  refine ⟨?_,sparse_beats hp (hm.room (hu.trans rho_ub.le) _) hd⟩
  rintro ⟨a,ha,he,h⟩
  have hg : PowerCeiling a p := he.below ha (fun _ => by positivity)
    (fun i j hij => Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      (by linarith))
  have hl : Low a := by
    intro C hC
    filter_upwards [he C hC] with i hi
    exact hi.trans (Real.rpow_le_rpow_of_exponent_le (by simp) hu)
  exact sparse_necessary hp hm hd ha hl hg ⟨1,one_pos,by simpa using h 1 one_pos⟩

theorem sparse_big (hp : 2 < p) (hu : p < rho) (hm : Apart m)
    (hd : ∀ k, 0 < d k) :
    (∃ a, Standard a ∧ PowerCeiling a p ∧
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, (a (m j-1):ℝ) ≤ K * d j) ↔
    Summable (fun j => (m j:ℝ) / (d j)^slopeExp p) := by
  constructor
  · rintro ⟨a,ha,he,h⟩
    exact sparse_necessary hp hm hd ha (Below.low he (subcritical_of_power hu)) he h
  intro hs
  obtain ⟨a,ha,he,h⟩ := (sparse_test hp hu.le hm hd).mpr hs
  exact ⟨a,ha,he.below ha (fun _ => by positivity)
    (fun i j hij => Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      (by linarith)),1,one_pos,by simpa using h 1 one_pos⟩

end AGrowth.Blocks
end
end

/-! ## SparseSharp -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

lemma apart_above (t : ℕ → ℕ) : ∃ m, Apart m ∧ ∀ j, t j ≤ m j-1 := by
  let m : ℕ → ℕ := Nat.rec (t 0+1) (fun j r => (128*r)^3 + t (j+1)+1)
  have h (j : ℕ) : t j < m j := by
    cases j with
    | zero => exact Nat.lt_succ_self _
    | succ j =>
      change t (j+1) < (128*m j)^3 + t (j+1)+1
      omega
  refine ⟨m,⟨fun j => lt_of_le_of_lt (Nat.zero_le _) (h j),fun j => ?_⟩,
    fun j => by have := h j; omega⟩
  change (128*m j)^3 ≤ (128*m j)^3 + t (j+1)+1
  omega

/-- No extra factor tending to infinity can be forced. In fact the witness
can have little-o upper growth, including at the endpoint. -/
theorem sharp_margin {p : ℝ} (hp : 2 < p) (hu : p ≤ rho)
    {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    ∃ a, Standard a ∧ Beats a (fun i => ((i:ℝ)+1)^p) ∧
      ∀ C : ℝ, 0 < C → ∀ M : ℕ, ∃ n ≥ M,
        C*(a n:ℝ) < ((n:ℝ)+1)^dual p * g n := by
  choose t ht using fun k : ℕ => eventually_atTop.mp
    (hg.eventually (eventually_gt_atTop (((2:ℝ)^k)^dual p)))
  obtain ⟨m,hm,h⟩ := apart_above t
  let d := fun j => ((m j:ℝ)*2^j)^dual p
  have hpos (j : ℕ) : (0:ℝ) < m j := by exact_mod_cast hm.1 j
  have hd (j : ℕ) : 0 < d j := by have := hpos j; unfold d; positivity
  have hs : Summable (fun j => (m j:ℝ)/(d j)^slopeExp p) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).congr
    intro j
    have := hpos j
    unfold d
    rw [← Real.rpow_mul (by positivity),(conjugate_identity hp).2.2.2,Real.rpow_one,
      div_pow,one_pow]
    field_simp
  obtain ⟨a,ha,he,hc⟩ := (sparse_test hp hu hm hd).mpr hs
  refine ⟨a,ha,he,fun C hC M => ?_⟩
  obtain ⟨j,hj,hM⟩ := ((hc C hC).and
    (hm.inc.tendsto_atTop.eventually (eventually_ge_atTop (M+1)))).exists
  refine ⟨m j-1,by omega,hj.trans_lt ?_⟩
  have ht' := ht j _ (h j)
  have := hpos j
  dsimp only [d]
  rw [Real.mul_rpow (by positivity) (by positivity),
    show (↑(m j-1:ℕ):ℝ)+1 = m j by exact_mod_cast Nat.sub_add_cancel (hm.1 j)]
  exact mul_lt_mul_of_pos_left ht' (Real.rpow_pos_of_pos this _)

end AGrowth.Blocks
end
end

/-! ## TraceCluster -/
section
open Finset Filter
noncomputable section
namespace AGrowth.Blocks

def Separated (q : ℝ) (m : ℕ → ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ i j, i ≤ j →
    (m j:ℝ) ≤ K*m i ∨ (m i:ℝ)^2 ≤ K*(m j:ℝ)^(q-1)

def LongGaps (q : ℝ) (m : ℕ → ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ i, (m i:ℝ)^2 ≤ K*(m (i+1):ℝ)^(q-1)

variable {m : ℕ → ℕ} {d : ℕ → ℝ} {q s : ℝ}

lemma long_subsequence (hmono : Monotone m) (ht : Tendsto m atTop atTop)
    (hs : Separated q m) :
    ∃ (r : ℕ → ℕ) (L : ℕ), r 0 = 0 ∧ StrictMono r ∧ 0 < L ∧
      LongGaps q (fun j => m (r j)) ∧
      ∀ j i, i < r (j+1) → m i ≤ L*m (r j) := by
  obtain ⟨K,hK,h⟩ := hs
  obtain ⟨L,hL⟩ := exists_nat_gt (K+1)
  have h1 : (1:ℝ) ≤ L := by linarith
  have hl : 1 ≤ L := by exact_mod_cast h1
  have avail (k : ℕ) : ∃ i, k < i ∧ L*m k < m i :=
    ((eventually_gt_atTop k).and (ht.eventually (eventually_gt_atTop (L*m k)))).exists
  have pick (k : ℕ) : ∃ j, (k < j ∧ L*m k < m j) ∧
      ∀ i < j, ¬ (k < i ∧ L*m k < m i) :=
    ⟨Nat.find (avail k),Nat.find_spec (avail k),fun _ hi => Nat.find_min (avail k) hi⟩
  choose F hF hmin using pick
  let r : ℕ → ℕ := Nat.rec 0 (fun _ k => F k)
  have spec (j : ℕ) : r j < r (j+1) ∧ L*m (r j) < m (r (j+1)) :=
    hF (r j)
  have hr := strictMono_nat_of_lt_succ (f := r) (fun j => (spec j).1)
  refine ⟨r,L,rfl,hr,hl,⟨K,hK,fun j => ?_⟩,?_⟩
  · rcases h _ _ (spec j).1.le with he|he
    · have h2 := mul_le_mul_of_nonneg_right (show K ≤ L by linarith)
        (Nat.cast_nonneg (α := ℝ) (m (r j)))
      exact ((spec j).2.not_ge (by exact_mod_cast he.trans h2)).elim
    exact he
  intro j i hi
  rcases le_or_gt i (r j) with hi'|hi'
  · exact (hmono hi').trans (Nat.le_mul_of_pos_left _ hl)
  exact le_of_not_gt (fun hv => hmin (r j) i hi ⟨hi',hv⟩)

lemma compress (hm : ∀ i, 0 < m i) (hmono : Monotone m) (ht : Tendsto m atTop atTop)
    (hs : Separated q m) (hq : 1 < q)
    (hd : ∀ j, 0 < d j) (hc : Summable (fun i => (m i:ℝ)/d i^s)) :
    ∃ (b : ℕ → ℕ) (c : ℕ → ℝ), (∀ i, 0 < b i) ∧ Tendsto b atTop atTop ∧
      LongGaps q b ∧ (∀ i, 0 < c i) ∧ Summable (fun i => (b i:ℝ)/c i^s) ∧
      ∀ a : ℕ → ℕ, StrictMono a → Smaller (fun i => (a (b i-1):ℝ)) c →
        Smaller (fun i => (a (m i-1):ℝ)) d := by
  classical
  obtain ⟨r,L,hr0,hr,hl,⟨K,hK,h⟩,hend⟩ := long_subsequence hmono ht hs
  have hfirst (j : ℕ) : r j < r (j+1) := hr (Nat.lt_succ_self _)
  choose t ht' hmin using fun j => exists_min_image (Ico (r j) (r (j+1))) d
    (nonempty_Ico.mpr (hfirst j))
  have hmem (j : ℕ) := mem_Ico.mp (ht' j)
  have htm : StrictMono t := strictMono_nat_of_lt_succ fun j =>
    (hmem j).2.trans_le (hmem (j+1)).1
  let b := fun j => L*m (r j)
  let c := fun j => d (t j)
  have hlow (j : ℕ) : m (r j) ≤ b j := Nat.le_mul_of_pos_left _ hl
  refine ⟨b,c,fun i => Nat.mul_pos hl (hm _),?_,⟨(L:ℝ)^2*K,by positivity,?_⟩,
    fun i => hd _,?_,?_⟩
  · exact tendsto_atTop_mono hlow (ht.comp hr.tendsto_atTop)
  · intro j
    have he := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ m (r (j+1)))
      (Nat.cast_le.mpr (hlow (j+1))) (sub_nonneg.mpr hq.le)
    have hw := (h j).trans (mul_le_mul_of_nonneg_left he hK.le)
    change (↑(L*m (r j):ℕ):ℝ)^2 ≤ _
    rw [Nat.cast_mul,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  · apply Summable.of_nonneg_of_le
      (fun i => div_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (hd _) _).le) _
      ((hc.comp_injective htm.injective).mul_left (L:ℝ))
    intro i
    change (↑(L*m (r i):ℕ):ℝ)/(d (t i))^s ≤ (L:ℝ)*((m (t i):ℝ)/(d (t i))^s)
    rw [Nat.cast_mul,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hmono (hmem i).1)) (by positivity)) (Real.rpow_pos_of_pos (hd _) _).le
  intro a ha he C hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he C hC)
  filter_upwards [eventually_ge_atTop (r N)] with i hi
  have hex : ∃ j, i < r (j+1) := ⟨i,(Nat.lt_succ_self i).trans_le (hr.id_le _)⟩
  let j := Nat.find hex
  have hhi : i < r (j+1) := Nat.find_spec hex
  have hlo : r j ≤ i := by
    cases hj : j with
    | zero => rw [hr0]; omega
    | succ k => exact le_of_not_gt (Nat.find_min hex (show k < j by omega))
  have hj : N ≤ j := Nat.le_of_lt_succ (hr.lt_iff_lt.mp (hi.trans_lt hhi))
  have hb : m i ≤ b j := hend j i hhi
  have hv : (a (m i-1):ℝ) ≤ (a (b j-1):ℝ) :=
    Nat.cast_le.mpr (ha.monotone (Nat.sub_le_sub_right hb 1))
  exact (mul_le_mul_of_nonneg_left hv hC.le).trans ((hN j hj).trans
    (hmin j i (mem_Ico.mpr ⟨hlo,hhi⟩)))

end AGrowth.Blocks
end
end

/-! ## TraceSpike -/
section
open Filter Finset Topology
noncomputable section
namespace AGrowth.Blocks

def spikeSize (r : ℕ) : ℝ := (↑(2^(10+r/2):ℕ):ℝ)

lemma big (r : ℕ) : 1 ≤ spikeSize r := by
  unfold spikeSize
  exact_mod_cast one_le_pow₀ (by decide : 1 ≤ (2:ℕ))

lemma spike (t : ℕ → ℕ) :
    ∃ x : ℕ → ℝ, (∀ i, 0 < x i) ∧ Summable (fun i => 1 / x i) ∧
      ∀ r, x (t r) ≤ spikeSize r := by
  let v := Allowance.sparse t
  refine ⟨fun i => (v.size i:ℝ),fun i => Nat.cast_pos.mpr (v.size_pos i),?_,
    fun r => Nat.cast_le.mpr (Allowance.sparse_le t r)⟩
  have hh : Summable (fun j => 16/(v.size j:ℝ)) :=
    summable_of_sum_le (fun i => by positivity) v.credit.2
  apply (hh.mul_left (1/16)).congr
  intro i
  ring

lemma two_spikes (i j : ℕ → ℕ) :
    ∃ x : ℕ → ℝ, (∀ k, 0 < x k) ∧ Summable (fun k => 1 / x k) ∧
      ∀ r, x (i r) ≤ spikeSize r ∧ x (j r) ≤ spikeSize r := by
  obtain ⟨x,hx,hxs,hxi⟩ := spike i
  obtain ⟨y,hy,hys,hyj⟩ := spike j
  refine ⟨fun k => min (x k) (y k),fun k => lt_min (hx k) (hy k),?_,fun r =>
    ⟨(min_le_left _ _).trans (hxi r),(min_le_right _ _).trans (hyj r)⟩⟩
  apply Summable.of_nonneg_of_le (fun k => (one_div_pos.mpr (lt_min (hx k) (hy k))).le)
    _ (hxs.add hys)
  intro k
  change 1 / min (x k) (y k) ≤ 1/x k + 1/y k
  rcases le_total (x k) (y k) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (one_div_pos.mpr (hy k)).le
  rw [min_eq_right h]
  exact le_add_of_nonneg_left (one_div_pos.mpr (hx k)).le

def Bad (q K n m : ℝ) : Prop :=
  K*n < m ∧ K*m^(q-1) < n^2 ∧ K*n^q < n^2 ∧ K*m^q < m^2

variable {q : ℝ} {m : ℕ → ℕ}

lemma large_power (hq : q < 2) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^q < (n:ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((|K|+1)^(1/(2-q)))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
  have hq' : 0 < 2-q := by linarith
  have h1 := Real.rpow_le_rpow (by positivity)
    (hN.le.trans (Nat.cast_le.mpr hn)) hq'.le
  rw [←Real.rpow_mul (by positivity),one_div_mul_cancel hq'.ne',Real.rpow_one] at h1
  have h2 : K < (n:ℝ)^((2:ℝ)-q) := by linarith only [le_abs_self K,h1]
  apply (mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos
    (show (0:ℝ) < n by positivity) q)).trans_le
  rw [←Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_two]

lemma bad_pairs (hq : 1 < q) (hq' : q < 2) (hm : ∀ i, 0 < m i)
    (hmo : Monotone m) (ht : Tendsto m atTop atTop) (h : ¬ Separated q m)
    (K : ℝ) (hK : 0 < K) (r : ℕ) :
    ∃ i j : ℕ, r ≤ i ∧ i ≤ j ∧ Bad q K (m i) (m j) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (large_power hq' K))
  let L := K+(m (N+r):ℝ)^2
  have hL : 0 < L := by unfold L; positivity
  unfold Separated at h
  push Not at h
  obtain ⟨i,j,hij,h1,h2⟩ := h L hL
  have hu : 1 ≤ (m j:ℝ)^(q-1) := Real.one_le_rpow (by exact_mod_cast hm j)
    (sub_nonneg.mpr hq.le)
  have h3 := (le_mul_of_one_le_right hL.le hu).trans_lt h2
  have hi : N+r < i := by
    by_contra! hh
    have hx : (m i:ℝ)^2 ≤ (m (N+r):ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left (hmo hh) 2
    unfold L at h3
    linarith only [hx,h3,hK]
  have hle : K ≤ L := le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨i,j,by omega,hij,
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans_lt h1,
    (mul_le_mul_of_nonneg_right hle (zero_le_one.trans hu)).trans_lt h2,
    hN i (by omega),hN j (by omega)⟩

end AGrowth.Blocks
end
end

/-! ## TraceRoom -/
section
open Filter Finset Topology
noncomputable section
namespace AGrowth.Blocks

variable {q p : ℝ} {m : ℕ → ℕ} {t : ℕ → ℝ}

lemma room_tail (hp : 2 < p) (hq : q < 2) (he : (q-1)*(p-1) = 1)
    (hm : ∀ i, 0 < m i) (ht : Tendsto m atTop atTop) (hs : LongGaps q m)
    (hpos : ∀ i, 0 < t i) (hc : Summable (fun j => (m j:ℝ)/t j)) :
    ∃ N : ℕ, Room p (fun i => m (i+N)) (fun i => t (i+N)) := by
  obtain ⟨K,hK,h⟩ := hs
  let D := 128^2*K
  have hD : 0 < D := by unfold D; positivity
  have hm' (j : ℕ) : (0:ℝ) < m j := Nat.cast_pos.mpr (hm j)
  have h1 (j : ℕ) : (↑((128*m j)^2:ℕ):ℝ) ≤ D*(m (j+1):ℝ)^(q-1) := by
    push_cast
    unfold D
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h j) (by norm_num)
  have lim := (ht.eventually (large_power hq D)).and
    (hc.tendsto_atTop_zero.eventually (gt_mem_nhds (show 0 < 1 / D^(p-1) by positivity)))
  obtain ⟨N,hN⟩ := eventually_atTop.mp lim
  refine ⟨N,fun _ => hm _,fun j => ?_⟩
  have hh := hN (j+N+1) (by omega)
  have hm1 := hm' (j+N+1)
  have hu : D*(m (j+N+1):ℝ)^(q-1) ≤ m (j+N+1) := by
    rw [Real.rpow_sub_one hm1.ne',←mul_div_assoc,div_le_iff₀ hm1,←pow_two]
    exact hh.1.le
  have hv := Real.rpow_le_rpow (Nat.cast_nonneg _) (h1 (j+N)) (show 0 ≤ p-1 by linarith)
  rw [Real.mul_rpow hD.le (by positivity),← Real.rpow_mul hm1.le,he,Real.rpow_one] at hv
  have hl := (div_lt_div_iff₀ (hpos _) (by positivity : 0 < D^(p-1))).mp hh.2
  rw [one_mul,mul_comm] at hl
  dsimp only
  rw [show j+1+N = j+N+1 by omega]
  exact ⟨by exact_mod_cast (h1 (j+N)).trans hu,hv.trans (hl.le.trans (le_max_right _ _))⟩

end AGrowth.Blocks
end
end

/-! ## TracePair -/
section
open Filter Finset
noncomputable section
namespace AGrowth.Blocks

def PairBound (b : ℕ → ℝ) (s : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≥ n,
    (m:ℝ) ≤ C*b (n-1)^s ∨
    (n:ℝ)^2 ≤ C*b (n-1) ∨
    (m:ℝ)^2 ≤ C*b (m-1) ∨
    (m:ℝ)*n^2 ≤ C*b (m-1)

variable {b : ℕ → ℝ} {s : ℝ}

lemma Path.pair (hb : ∀ i, 0 < b i) (hm : Monotone b) (h : Path b)
    (hs : 0 < s) (hw : ∃ D : ℝ, 0 < D ∧ ∀ i, b i ≤ D*((i:ℝ)+1)*b i^s) : PairBound b s := by
  obtain ⟨e,f,he,ht⟩ := h
  obtain ⟨D,hD,hd⟩ := hw
  let K := 1+∑' j, cost b e f j
  have hK : 0 < K := add_pos_of_pos_of_nonneg one_pos
    (tsum_nonneg (fun j => (cost_pos hb e f j).le))
  let H := K+K*D
  have hh : K ≤ H := le_add_of_nonneg_right (by positivity)
  have hd' : K*D ≤ H := le_add_of_nonneg_left hK.le
  have hg := gm.comp he
  let N := fun j => grid (e (j+1))
  have ht' : StrictMono N := fun _ _ hj => hg (Nat.succ_lt_succ hj)
  have hall (n : ℕ) : ∃ j, n ≤ N j :=
    (ht'.tendsto_atTop.eventually (eventually_ge_atTop _)).exists
  let r := fun n => Nat.find (hall n)
  have hright (n : ℕ) : n ≤ N (r n) := Nat.find_spec (hall n)
  have hleft (n : ℕ) (hn : grid (e 0) ≤ n) : grid (e (r n)) ≤ n := by
    cases hj : r n with
    | zero => exact hn
    | succ j => exact le_of_not_ge (Nat.find_min (hall n) (show j < r n by omega))
  have pay (n : ℕ) (hn : grid (e 0) ≤ n) :
      (N (r n):ℝ) ≤ H*b (n-1)^s ∧ (N (r n):ℝ)*due e f (r n) ≤ H*b (n-1) := by
    let j := r n
    let S := grid (e j)
    have sp : 0 < S := gp _
    have sp' : (0:ℝ) < S := by positivity
    have hle : S-1 ≤ n-1 := Nat.sub_le_sub_right (hleft n hn) _
    have h1 : cost b e f j ≤ K :=
      (ht.le_tsum j (fun k _ => (cost_pos hb e f k).le)).trans (le_add_of_nonneg_left one_pos.le)
    rw [cost_eq] at h1
    have h2 : (N j:ℝ)*((S:ℝ)+due e f j) ≤ K*b (S-1) := (div_le_iff₀ (hb _)).mp h1
    constructor
    · have h3 := hd (S-1)
      rw [show (↑(S-1:ℕ):ℝ)+1 = S by exact_mod_cast Nat.sub_add_cancel sp] at h3
      have h4 := Real.rpow_le_rpow (hb _).le (hm hle) hs.le
      have h5 : (N j:ℝ)*S ≤ K*(D*S*b (n-1)^s) := by
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _))
          (Nat.cast_nonneg (α := ℝ) (N j))).trans (h2.trans
          (mul_le_mul_of_nonneg_left (h3.trans
            (mul_le_mul_of_nonneg_left h4 (by positivity))) hK.le))
      apply le_trans _ (mul_le_mul_of_nonneg_right hd' (Real.rpow_pos_of_pos (hb (n-1)) s).le)
      apply le_of_mul_le_mul_right _ sp'
      exact h5.trans (le_of_eq (by ring))
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left sp'.le)
      (Nat.cast_nonneg (α := ℝ) (N j))).trans (h2.trans (mul_le_mul hh (hm hle)
        (hb _).le (hK.le.trans hh)))
  have ordinary (n : ℕ) (hn : grid (e 0) ≤ n) (h : f (r n) ≠ true) :
      (n:ℝ)^2 ≤ H*b (n-1) := by
    have hi := (pay n hn).2
    rw [due,if_neg h] at hi
    rw [pow_two]
    exact (mul_self_le_mul_self (by positivity) (Nat.cast_le.mpr (hright n))).trans hi
  refine ⟨H,hK.trans_le hh,?_⟩
  filter_upwards [eventually_ge_atTop (grid (e 0))] with n hn m hnm
  have hm' := hn.trans hnm
  have hr : r n ≤ r m := Nat.find_min' (hall n) (hnm.trans (hright m))
  rcases hr.eq_or_lt with heq | hr
  · have h := hright m
    rw [←heq] at h
    exact Or.inl ((Nat.cast_le.mpr h).trans (pay n hn).1)
  right
  by_cases hi : f (r n) = true
  · right
    by_cases hj : f (r m) = true
    · right
      have hx : n^2 ≤ due e f (r m) :=
        (Nat.pow_le_pow_left (hright n) _).trans (owed he hi hj hr)
      have hx' : (n:ℝ)^2 ≤ due e f (r m) := by exact_mod_cast hx
      exact (mul_le_mul (Nat.cast_le.mpr (hright m)) hx' (by positivity)
        (by positivity)).trans (pay m hm').2
    exact Or.inl (ordinary m hm' hj)
  exact Or.inl (ordinary n hn hi)

end AGrowth.Blocks
end
end

/-! ## TraceFatal -/
section
open Filter Finset Topology
noncomputable section
namespace AGrowth.Blocks

variable {n m A B q s C R F : ℝ}

lemma Bad.excludes (hq : 1 < q) (hs : 0 < s) (hqs : q*s = 1)
    (hn : 0 < n) (hm : 0 < m) (hF : 1 ≤ F) (hC : 0 < C) (hr : C ≤ R)
    (ha : 0 ≤ A) (ha' : A ≤ (n*F)^q) (hb' : B ≤ (m*F)^q)
    (h : Bad q (R*F^q) n m)
    (hcase : m ≤ C*A^s ∨ n^2 ≤ C*A ∨ m^2 ≤ C*B ∨ m*n^2 ≤ C*B) : False := by
  have hf : 0 < F := zero_lt_one.trans_le hF
  have hR := hC.trans_le hr
  have h1 : C*A ≤ R*F^q*n^q := by
    apply (mul_le_mul hr ha' ha hR.le).trans
    rw [Real.mul_rpow hn.le hf.le]
    exact le_of_eq (by ring)
  have h2 : C*B ≤ R*F^q*m^q := by
    apply (mul_le_mul_of_nonneg_left hb' hC.le).trans
    apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (m*F)^q)).trans
    rw [Real.mul_rpow hm.le hf.le]
    exact le_of_eq (by ring)
  rcases hcase with hc|hc|hc|hc
  · have h3 := Real.rpow_le_rpow ha ha' hs.le
    rw [←Real.rpow_mul (by positivity),hqs,Real.rpow_one] at h3
    have h4 : F ≤ F^q := by simpa using Real.rpow_le_rpow_of_exponent_le hF hq.le
    apply h.1.not_ge
    exact (hc.trans (mul_le_mul hr (h3.trans (mul_le_mul_of_nonneg_left h4 hn.le))
      (Real.rpow_nonneg ha _) hR.le)).trans (le_of_eq (by ring))
  · exact h.2.2.1.not_ge (hc.trans h1)
  · exact h.2.2.2.not_ge (hc.trans h2)
  · have h3 := mul_lt_mul_of_pos_left h.2.1 hm
    apply h3.not_ge
    refine (hc.trans h2).trans (le_of_eq ?_)
    rw [Real.rpow_sub_one hm.ne']
    field_simp

variable {b : ℕ → ℝ} {u : ℕ → ℕ}

/-- A failed pair test produces one summable budget excluding every realization. -/
lemma obstruction (hq : 1 < q) (hq' : q < 2) (hs : 0 < s) (hid : q*s = 1)
    (hm : ∀ i, 0 < u i) (hmo : Monotone u) (ht : Tendsto u atTop atTop)
    (h : ¬ Separated q u) :
    ∃ d : ℕ → ℝ, (∀ i, 0 < d i) ∧ Summable (fun i => (u i:ℝ)/d i^s) ∧
      ∀ a : ℕ → ℕ, PairBound (fun i => (a i:ℝ)) s →
        ¬ (∀ᶠ i in atTop, (a (u i-1):ℝ) ≤ d i) := by
  have hu (i : ℕ) : (0:ℝ) < u i := Nat.cast_pos.mpr (hm _)
  have hf (r : ℕ) : 0 < spikeSize r := zero_lt_one.trans_le (big r)
  choose i j hir hij hbad using fun r : ℕ =>
    bad_pairs hq hq' hm hmo ht h (((r:ℝ)+1)*(spikeSize r)^q)
      (by have := hf r; positivity) r
  obtain ⟨x,hx,hsx,hmin⟩ := two_spikes i j
  let d := fun k => ((u k:ℝ)*x k)^q
  refine ⟨d,fun k => Real.rpow_pos_of_pos (mul_pos (hu k) (hx k)) _,?_,?_⟩
  · apply hsx.congr
    intro k
    have := hu k
    have := hx k
    unfold d
    rw [←Real.rpow_mul (by positivity),hid,Real.rpow_one]
    field_simp
  intro a ha hall
  obtain ⟨C,hC,hcase⟩ := ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hall.and (ht.eventually hcase))
  obtain ⟨l,hl⟩ := exists_nat_gt C
  let r := l+N
  have hir' := hir r
  have hij' := hij r
  have hc : C ≤ (r:ℝ)+1 := hl.le.trans (by exact_mod_cast (show l ≤ r+1 by unfold r; omega))
  have h1 := hN (i r) (by unfold r at *; omega)
  have h2 := hN (j r) (by unfold r at *; omega)
  have hv (k : ℕ) (hk : x k ≤ spikeSize r) : d k ≤ ((u k:ℝ)*spikeSize r)^q :=
    Real.rpow_le_rpow (mul_pos (hu k) (hx k)).le (mul_le_mul_of_nonneg_left hk (hu k).le)
      (zero_le_one.trans hq.le)
  exact (hbad r).excludes hq hs hid (hu _) (hu _) (big r) hC hc (Nat.cast_nonneg (a (u (i r)-1)))
    (h1.1.trans (hv _ (hmin r).1)) (h2.1.trans (hv _ (hmin r).2)) (h1.2 _ (hmo hij'))

end AGrowth.Blocks
end
end

/-! ## TraceLaw -/
section
open Filter Finset Topology
noncomputable section
namespace AGrowth.Blocks

variable {m a : ℕ → ℕ} {d : ℕ → ℝ} {p : ℝ}

def Realize (p : ℝ) (m : ℕ → ℕ) (d : ℕ → ℝ) :=
  ∃ a, Standard a ∧ Beats a (fun i => ((i:ℝ)+1)^p) ∧
    Smaller (fun j => (a (m j-1):ℝ)) d

def Interpolates (p : ℝ) (m : ℕ → ℕ) :=
  ∀ d : ℕ → ℝ, (∀ i, 0 < d i) →
    Summable (fun j => (m j:ℝ)/d j^slopeExp p) → Realize p m d

lemma dual_limits (hp : 2 < p) :
    1 < dual p ∧ dual p < 2 ∧ (dual p-1)*(p-1) = 1 := by
  have h : 0 < p-1 := by linarith
  unfold dual
  exact ⟨(lt_div_iff₀ h).mpr (by linarith),
    (div_lt_iff₀ h).mpr (by linarith),by rw [sub_mul,div_mul_cancel₀ _ h.ne']; ring⟩

lemma realize_long (hp : 2 < p) (hm : ∀ j, 0 < m j) (ht : Tendsto m atTop atTop)
    (hs : LongGaps (dual p) m) (hd : ∀ k, 0 < d k)
    (hc : Summable (fun i => (m i:ℝ)/d i^slopeExp p)) : Realize p m d := by
  obtain ⟨_,hq,he⟩ := dual_limits hp
  obtain ⟨N,hN⟩ := room_tail hp hq he hm ht hs (fun i => Real.rpow_pos_of_pos (hd i) _) hc
  obtain ⟨a,ha,hg,h⟩ := sparse_beats (d := fun j => d (j+N)) hp hN
    (fun _ => hd _) ((summable_nat_add_iff N).mpr hc)
  refine ⟨a,ha,hg,fun C hC => ?_⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (h C hC)
  filter_upwards [eventually_ge_atTop (J+N)] with i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show N ≤ i by omega)
  exact hJ k (by omega)

theorem interpolate_of_separated (hp : 2 < p)
    (hm : ∀ i, 0 < m i) (hmo : Monotone m) (ht : Tendsto m atTop atTop)
    (h : Separated (dual p) m) : Interpolates p m := by
  intro d hd hs
  obtain ⟨b,c,hb,ht',hl,hc,hsc,hu⟩ :=
    compress hm hmo ht h (dual_limits hp).1 hd hs
  obtain ⟨a,ha,he,hd'⟩ := realize_long hp hb ht' hl hc hsc
  exact ⟨a,ha,he,hu a ha.1 hd'⟩

lemma path_self (ha : Standard a) (hl : Low a) : Path (fun i => (a i:ℝ)) := by
  have hi (i : ℕ) : (0:ℝ) < a i := Nat.cast_pos.mpr (ha.2.1 i)
  exact (path_iff hi).mpr (necessary ha (fun _ _ h => Nat.cast_le.mpr (ha.1.monotone h))
    ⟨1,one_pos,by simp⟩ hl)

theorem pair_bound (hp : 2 < p) (ha : Standard a)
    (hl : Low a) (he : PowerCeiling a p) :
    PairBound (fun i => (a i:ℝ)) (slopeExp p) := by
  have hi (i : ℕ) : (0:ℝ) < a i := Nat.cast_pos.mpr (ha.2.1 i)
  exact Path.pair hi (fun _ _ h => Nat.cast_le.mpr (ha.1.monotone h))
    (path_self ha hl) (conjugate_identity hp).1 (dual_width (standard_iff.mp ha) hp he)

/-- The precise geometry of every nondecreasing unbounded index sequence on which
the one-point summability condition guarantees simultaneous interpolation. -/
theorem interpolation (hp : 2 < p) (hu : p ≤ rho)
    (hm : ∀ i, 0 < m i) (hmo : Monotone m) (ht : Tendsto m atTop atTop) :
    Interpolates p m ↔ Separated (dual p) m := by
  refine ⟨fun h => ?_, interpolate_of_separated hp hm hmo ht⟩
  by_contra hn
  obtain ⟨hq,hq',_⟩ := dual_limits hp
  obtain ⟨d,hd,hs,hd'⟩ := obstruction hq hq' (conjugate_identity hp).1
    (conjugate_identity hp).2.2.2 hm hmo ht hn
  obtain ⟨a,ha,he,hg⟩ := h d hd hs
  have hc : PowerCeiling a p := he.below ha (fun _ => by positivity)
    (fun i j hij => Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      (by linarith))
  have hl : Low a := by
    intro C hC
    filter_upwards [he C hC] with i hi
    exact hi.trans (Real.rpow_le_rpow_of_exponent_le (by simp) hu)
  exact hd' a (pair_bound hp ha hl hc) (by simpa using hg 1 one_pos)

end AGrowth.Blocks
end
end

/-! ## TraceFinal -/
section
open Filter Finset Topology
noncomputable section
namespace AGrowth.Blocks

variable {m : ℕ → ℕ} {d : ℕ → ℝ} {p q : ℝ}

def RealizeBig (p : ℝ) (m : ℕ → ℕ) (d : ℕ → ℝ) :=
  ∃ a, Standard a ∧ PowerCeiling a p ∧
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, (a (m i-1):ℝ) ≤ K*d i

theorem big_iff_small (hp : 2 < p) (hu : p < rho) (ht : Tendsto m atTop atTop) :
    RealizeBig p m d ↔ Realize p m d := by
  constructor
  · rintro ⟨a,ha,he,K,hK,h⟩
    have hl := Below.low he (subcritical_of_power hu)
    have hpos (i : ℕ) : (0:ℝ) < a i := Nat.cast_pos.mpr (ha.2.1 _)
    obtain ⟨b,hb,hg⟩ := beats_of_path hpos (fun _ _ h => Nat.cast_le.mpr (ha.1.monotone h))
      (path_self ha hl)
    obtain ⟨B,hB,hbb⟩ := he
    refine ⟨b,hb,fun C hC => ?_,fun C hC => ?_⟩
    · filter_upwards [hg (C*B) (by positivity)] with i hi
      apply le_of_mul_le_mul_left _ hB
      rw [←mul_assoc,mul_comm B C]
      exact hi.trans (hbb i)
    have htop : Tendsto (fun j => m j - 1) atTop atTop := by
      apply tendsto_atTop.mpr
      intro N
      filter_upwards [ht.eventually (eventually_ge_atTop (N+1))] with j hj
      omega
    filter_upwards [htop.eventually (hg (K*C) (by positivity)),h] with i hi hj
    apply le_of_mul_le_mul_left _ hK
    rw [←mul_assoc]
    exact hi.trans hj
  rintro ⟨a,ha,he,h⟩
  exact ⟨a,ha,he.below ha (fun _ => by positivity)
    (fun i j hij => Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      (by linarith)),1,one_pos,by simpa using h 1 one_pos⟩

theorem interpolation_big (hp : 2 < p) (hu : p < rho)
    (hm : ∀ i, 0 < m i) (hmo : Monotone m) (ht : Tendsto m atTop atTop) :
    (∀ d : ℕ → ℝ, (∀ i, 0 < d i) →
      Summable (fun j => (m j:ℝ)/d j^slopeExp p) → RealizeBig p m d) ↔
    Separated (dual p) m := by
  simp_rw [big_iff_small hp hu ht]
  exact interpolation hp hu.le hm hmo ht

lemma separated_iff_long (hq : 1 < q) (hm : ∀ i, 0 < m i) (hmo : Monotone m)
    (hfast : ∀ K : ℝ, ∀ᶠ j in atTop, K*m j < (m (j+1):ℝ)) :
    Separated q m ↔ LongGaps q m := by
  constructor
  · rintro ⟨K,hK,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hfast K)
    let B := K+(m N:ℝ)^2
    have hb : K ≤ B := le_add_of_nonneg_right (sq_nonneg _)
    refine ⟨B,hK.trans_le hb,fun j => ?_⟩
    have h1 : 1 ≤ (m (j+1):ℝ)^(q-1) := Real.one_le_rpow (by exact_mod_cast hm _)
      (sub_nonneg.mpr hq.le)
    rcases le_total j N with hj|hj
    · have h2 : (m j:ℝ)^2 ≤ (m N:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left (hmo hj) _
      exact h2.trans ((le_add_of_nonneg_left hK.le).trans
        (le_mul_of_one_le_right (hK.le.trans hb) h1))
    exact ((h j _ (Nat.le_succ j)).resolve_left (hN j hj).not_ge).trans
      (mul_le_mul_of_nonneg_right hb (zero_le_one.trans h1))
  rintro ⟨K,hK,h⟩
  refine ⟨K+1,by positivity,fun i j hij => ?_⟩
  rcases hij.eq_or_lt with rfl|hij
  · left
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  right
  exact (h i).trans (mul_le_mul (by linarith)
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (hmo hij)) (sub_nonneg.mpr hq.le))
    (by positivity) (by positivity))

theorem rapid_interpolation (hp : 2 < p) (hu : p ≤ rho)
    (hm : ∀ i, 0 < m i) (hmo : Monotone m) (ht : Tendsto m atTop atTop)
    (hfast : ∀ K : ℝ, ∀ᶠ j in atTop, K*m j < (m (j+1):ℝ)) :
    Interpolates p m ↔ ∃ K : ℝ, 0 < K ∧ ∀ i, (m i:ℝ)^2 ≤ K*(m (i+1):ℝ)^(dual p-1) :=
  (interpolation hp hu hm hmo ht).trans (separated_iff_long (dual_limits hp).1 hm hmo hfast)

end AGrowth.Blocks
end
end

/-! ## Dependency audit -/

#print axioms AGrowth.Blocks.Plan.normal
#print axioms AGrowth.Blocks.Layout.consecutive
#print axioms AGrowth.Blocks.Layout.rows
#print axioms AGrowth.Blocks.Layout.build
#print axioms AGrowth.Blocks.sufficient
#print axioms AGrowth.Blocks.phase_paid
#print axioms AGrowth.Blocks.allowance
#print axioms AGrowth.Blocks.signals_low
#print axioms AGrowth.Blocks.Signals.divide
#print axioms AGrowth.Blocks.Signals.spacings
#print axioms AGrowth.Blocks.Signals.pay_left
#print axioms AGrowth.Blocks.Signals.pay_right
#print axioms AGrowth.Blocks.lift_plan
#print axioms AGrowth.Blocks.necessary
#print axioms AGrowth.Blocks.general_ceiling
#print axioms AGrowth.Blocks.Plan.path
#print axioms AGrowth.Blocks.Reserve.pay
#print axioms AGrowth.Blocks.path_iff
#print axioms AGrowth.Blocks.finite_of_path
#print axioms AGrowth.Blocks.path_of_finite
#print axioms AGrowth.Blocks.finite_iff
#print axioms AGrowth.Blocks.dp_iff
#print axioms AGrowth.Blocks.value_iff
#print axioms AGrowth.Blocks.bounded_sufficient
#print axioms AGrowth.Blocks.cost_test
#print axioms AGrowth.Blocks.dynamic_test
#print axioms AGrowth.rho_ident
#print axioms AGrowth.packing_lower
#print axioms AGrowth.ASeq.overlap_low
#print axioms AGrowth.ASeq.scarce_low
#print axioms AGrowth.Edge.extract_rotation
#print axioms AGrowth.Blocks.Plan.prices
#print axioms AGrowth.ratio_low
#print axioms AGrowth.series_low
#print axioms AGrowth.critical_law
#print axioms AGrowth.subcritical_law
#print axioms AGrowth.Peak.extend
#print axioms AGrowth.Peak.estimate
#print axioms AGrowth.Peak.critical_example
#print axioms AGrowth.strict_jump
#print axioms AGrowth.failure
#print axioms AGrowth.Blocks.small_divisor
#print axioms AGrowth.Blocks.beats_of_path
#print axioms AGrowth.Blocks.margin_test
#print axioms AGrowth.Blocks.Windows.path
#print axioms AGrowth.Blocks.sparse_path
#print axioms AGrowth.Blocks.sparse_test
#print axioms AGrowth.Blocks.sparse_big
#print axioms AGrowth.Blocks.sharp_margin
#print axioms AGrowth.Blocks.Path.pair
#print axioms AGrowth.Blocks.obstruction
#print axioms AGrowth.Blocks.interpolate_of_separated
#print axioms AGrowth.Blocks.pair_bound
#print axioms AGrowth.Blocks.interpolation
#print axioms AGrowth.Blocks.big_iff_small
#print axioms AGrowth.Blocks.interpolation_big
#print axioms AGrowth.Blocks.rapid_interpolation
