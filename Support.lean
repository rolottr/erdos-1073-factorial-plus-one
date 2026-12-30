/-
The definitions of Nat.Composite and A and the body of Target are from
Formal Conjectures (Apache 2.0, Copyright 2025 The Formal Conjectures Authors).
See PRIOR_WORK.md for the pinned files.
-/
import Mathlib

open Nat Filter Finset Asymptotics Topology
open scoped Classical
noncomputable section

abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace Erdos1073

noncomputable def A (x : ℕ) : ℝ := {u | u.Composite ∧ ∃ n, n ! + 1 ≡ 0 [MOD u] ∧ u < x}.ncard

def Target : Prop :=
    ∃ (o : ℕ → ℝ), o =o[atTop] (1 : ℕ → ℝ) ∧ ∀ x, A x ≤ x ^ (o x)

def hits (x : ℕ) : Finset ℕ :=
  (range x).filter fun u => u.Composite ∧ ∃ n, u ∣ n ! + 1

theorem mem_hits {x u : ℕ} :
    u ∈ hits x ↔ u < x ∧ u.Composite ∧ ∃ n, u ∣ n ! + 1 := by
  simp [hits]

theorem A_eq (x : ℕ) : A x = ((hits x).card : ℝ) := by
  unfold A
  rw [← Set.ncard_coe_finset]
  congr 2
  ext u
  simp only [Set.mem_ofPred, mem_coe, mem_hits, Nat.modEq_zero_iff_dvd]
  grind

def primesTo (y : ℕ) : Finset ℕ := (range (y + 1)).filter Nat.Prime

theorem mem_primesTo {p y : ℕ} : p ∈ primesTo y ↔ p ≤ y ∧ p.Prime := by
  simp [primesTo]

def pairs (y : ℕ) : Finset (ℕ × ℕ) :=
  ((primesTo y) ×ˢ (primesTo y)).filter fun e =>
    e.1 ≤ e.2 ∧ ∃ n, e.1 * e.2 ∣ n ! + 1

theorem mem_pairs {p q y : ℕ} :
    (p,q) ∈ pairs y ↔ p.Prime ∧ q.Prime ∧ p ≤ q ∧ q ≤ y ∧ ∃ n, p*q ∣ n ! + 1 := by
  simp only [pairs, mem_filter, mem_product, mem_primesTo]
  grind

def active (y : ℕ) : Finset ℕ := (pairs y).image Prod.fst ∪ (pairs y).image Prod.snd

theorem mem_active {p q y : ℕ} (h : (p,q) ∈ pairs y) : p ∈ active y ∧ q ∈ active y :=
  ⟨mem_union_left _ (mem_image_of_mem Prod.fst h),
   mem_union_right _ (mem_image_of_mem Prod.snd h)⟩

theorem pair_injection {y : ℕ} :
    Set.InjOn (fun e : ℕ × ℕ => e.1 * e.2) (pairs y : Set (ℕ × ℕ)) := by
  rintro ⟨p,q⟩ hpq ⟨a,b⟩ hab (he : p*q = a*b)
  obtain ⟨hp,hq,hl,-,-⟩ := mem_pairs.mp hpq
  obtain ⟨ha,hb,hr,-,-⟩ := mem_pairs.mp hab
  have hpab : p ∣ a*b := he ▸ dvd_mul_right p q
  have hapq : a ∣ p*q := he.symm ▸ dvd_mul_right a b
  rw [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp ha, Nat.prime_dvd_prime_iff_eq hp hb] at hpab
  rw [ha.dvd_mul, Nat.prime_dvd_prime_iff_eq ha hp, Nat.prime_dvd_prime_iff_eq ha hq] at hapq
  have hpa : p = a := by omega
  subst a
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he)

theorem pairs_le (y : ℕ) : (pairs y).card ≤ (hits (y^2+1)).card := by
  apply card_le_card_of_injOn (fun e : ℕ × ℕ => e.1 * e.2) _ pair_injection
  rintro ⟨p,q⟩ h
  obtain ⟨hp,hq,hl,hr,hw⟩ := mem_pairs.mp h
  exact mem_hits.mpr ⟨Nat.lt_succ_of_le (by rw [sq]; exact Nat.mul_le_mul (hl.trans hr) hr),
    ⟨one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le, Nat.not_prime_mul hp.ne_one hq.ne_one⟩, hw⟩

theorem active_le (y : ℕ) : ((active y).card : ℝ) ≤ 2 * A (y^2+1) := by
  rw [A_eq, two_mul]
  exact_mod_cast (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (pairs_le y)) (card_image_le.trans (pairs_le y)))

def fibre (S : Finset ℕ) (d : ℕ) := S.filter fun n => d ∣ n ! + 1

def clipped (S : Finset ℕ) (y L : ℕ) :=
  ∑ p ∈ primesTo y, (min L (fibre S p).card + min L (fibre S (p*p)).card)

theorem clipped_le (S : Finset ℕ) (y L : ℕ) :
    clipped S y L ≤ S.card + L * (pairs y).card := by
  let strict := (pairs y).filter (fun e => e.1 < e.2)
  let diagonal := (pairs y).filter (fun e => ¬ e.1 < e.2)
  let bad := strict.image Prod.snd
  let good := (primesTo y).filter (fun p => p ∉ bad)
  have no_share : ∀ p ∈ good, ∀ q ∈ good, p < q → ∀ n ∈ fibre S p, n ∉ fibre S q := by
    intro p hp q hq hlt n hnp hnq
    obtain ⟨hp',-⟩ := mem_filter.mp hp
    obtain ⟨hq',hne⟩ := mem_filter.mp hq
    obtain ⟨-,pp⟩ := mem_primesTo.mp hp'
    obtain ⟨hy,pq⟩ := mem_primesTo.mp hq'
    have hmul := (Nat.coprime_primes pp pq |>.mpr hlt.ne).mul_dvd_of_dvd_of_dvd
      (mem_filter.mp hnp).2 (mem_filter.mp hnq).2
    exact hne (mem_image.mpr ⟨(p,q), mem_filter.mpr
      ⟨mem_pairs.mpr ⟨pp,pq,hlt.le,hy,n,hmul⟩,hlt⟩,rfl⟩)
  have hdis : (good : Set ℕ).PairwiseDisjoint (fibre S) := by
    intro p hp q hq hne
    refine disjoint_left.mpr fun n hn hn' => ?_
    rcases lt_or_gt_of_ne hne with h | h
    · exact no_share p hp q hq h n hn hn'
    · exact no_share q hq p hp h n hn' hn
  have hgood : ∑ p ∈ good, min L (fibre S p).card ≤ S.card := by
    refine (sum_le_sum (fun p (_ : p ∈ good) => min_le_right L (fibre S p).card)).trans ?_
    rw [← card_biUnion hdis]
    exact card_le_card fun n hn => by
      obtain ⟨p,-,hp⟩ := mem_biUnion.mp hn
      exact (mem_filter.mp hp).1
  have hfirst : ∑ p ∈ primesTo y, min L (fibre S p).card ≤ S.card + L * strict.card := by
    rw [← sum_filter_add_sum_filter_not (primesTo y) (fun p => p ∉ bad)]
    refine Nat.add_le_add hgood ?_
    simp only [not_not]
    refine (sum_le_sum (fun p _ => min_le_left L (fibre S p).card)).trans ?_
    rw [sum_const, smul_eq_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left L ((card_le_card (fun p hp => (mem_filter.mp hp).2 :
      ((primesTo y).filter (fun p => p ∈ bad)) ⊆ bad)).trans card_image_le)
  have hlift : ∑ p ∈ primesTo y, min L (fibre S (p*p)).card ≤ L * diagonal.card := by
    let has := fun p => (fibre S (p*p)).Nonempty
    rw [← sum_filter_add_sum_filter_not (primesTo y) has]
    have hz : ∑ p ∈ (primesTo y).filter (fun p => ¬has p), min L (fibre S (p*p)).card = 0 := by
      apply sum_eq_zero
      intro p hp
      have he := not_nonempty_iff_eq_empty.mp (mem_filter.mp hp).2
      simp [he]
    rw [hz, add_zero]
    refine (sum_le_sum (fun p _ => min_le_left L (fibre S (p*p)).card)).trans ?_
    rw [sum_const, smul_eq_mul, Nat.mul_comm]
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun p : ℕ => (p,p))
    · intro p hp
      obtain ⟨hp',n,hn⟩ := mem_filter.mp hp
      obtain ⟨hy,pp⟩ := mem_primesTo.mp hp'
      exact mem_filter.mpr ⟨mem_pairs.mpr ⟨pp,pp,le_rfl,hy,n,(mem_filter.mp hn).2⟩,lt_irrefl p⟩
    · exact fun _ _ _ _ he => congrArg Prod.fst he
  unfold clipped
  rw [sum_add_distrib]
  have hparts : strict.card + diagonal.card = (pairs y).card := card_filter_add_card_filter_not ..
  exact (Nat.add_le_add hfirst hlift).trans_eq (by rw [add_assoc, ← Nat.left_distrib, hparts])

theorem clipped_A (S : Finset ℕ) (y L : ℕ) :
    (clipped S y L : ℝ) ≤ S.card + L * A (y^2+1) := by
  rw [A_eq]
  exact_mod_cast (clipped_le S y L).trans (Nat.add_le_add_left (Nat.mul_le_mul_left L (pairs_le y)) _)


def Larger (q : ℕ) : Prop := ∃ p, (p,q) ∈ pairs q

theorem larger_active {q y : ℕ} (h : Larger q) (hle : q ≤ y) : q ∈ active y := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨a,b,c,-,d⟩ := mem_pairs.mp hp
  exact (mem_active (mem_pairs.mpr ⟨a,b,c,hle,d⟩)).2

def TailBound (s : ℝ) (t : ℕ) : Prop :=
  ∀ y : ℕ, t ≤ y → 4 * ((active y).card : ℝ)^2 ≤ (y : ℝ)^s

theorem tail_sum {s : ℝ} {t : ℕ} (h : TailBound s t) (U : Finset ℕ)
    (hu : ∀ q ∈ U, t ≤ q ∧ Larger q) :
    (∑ q ∈ U, 1 / (q : ℝ)^s) + 1 / (2 * ((U.card : ℝ) + 1)) ≤ 1 / 2 := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert q U hlt ih =>
    have hq := hu q (mem_insert_self ..)
    have hU : ∀ p ∈ U, t ≤ p ∧ Larger p := fun p hp => hu p (mem_insert_of_mem hp)
    specialize ih hU
    have hnot : q ∉ U := fun hmem => lt_irrefl q (hlt q hmem)
    have hsub : insert q U ⊆ active q := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact larger_active hq.2 le_rfl
      · exact larger_active (hU p hp).2 (hlt p hp).le
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hcard
    have hc : (U.card : ℝ) + 1 ≤ (active q).card := by exact_mod_cast hcard
    have hden : 2 * ((U.card : ℝ) + 1) * ((U.card : ℝ) + 1 + 1) ≤ (q : ℝ)^s := by
      have hsq := pow_le_pow_left₀ (by positivity) hc 2
      nlinarith [h q hq.1, sq_nonneg (U.card : ℝ)]
    have hdiff : 1 / (q : ℝ)^s ≤
        1 / (2 * ((U.card : ℝ) + 1)) - 1 / (2 * ((U.card : ℝ) + 1 + 1)) := by
      refine (one_div_le_one_div_of_le (by positivity) hden).trans_eq ?_
      field_simp
      ring
    rw [sum_insert hnot, card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    linarith

theorem peel {u x t : ℕ} (h : u ∈ hits x) (hlarge : t ! + 2 ≤ u) :
    ∃ q v : ℕ, t ≤ q ∧ q < x ∧ Larger q ∧ v ∈ hits x ∪ active x ∧ u = q * v := by
  obtain ⟨hx,⟨hu,hnp⟩,n,hd⟩ := mem_hits.mp h
  have htn : t < n := by
    by_contra! hnt
    have hu' := Nat.le_of_dvd (by positivity) hd
    have := Nat.factorial_le hnt
    omega
  obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
  obtain ⟨w, hw⟩ := hpu
  have hw1 : w ≠ 1 := by
    rintro rfl
    simp at hw
    exact hnp (hw.symm ▸ hp)
  obtain ⟨q,hq,hqw⟩ := Nat.exists_prime_and_dvd hw1
  obtain ⟨r, hr⟩ := hqw
  have hprod : u = min p q * max p q * r := by
    rw [min_mul_max, hw, hr, mul_assoc]
  have hpr : (min p q).Prime ∧ (max p q).Prime := by
    rcases le_total p q with he|he
    · simpa [min_eq_left he, max_eq_right he] using And.intro hp hq
    · simpa [min_eq_right he, max_eq_left he] using And.intro hq hp
  let a := min p q
  let b := max p q
  have hab : a ≤ b := min_le_max
  have hdab : a*b ∣ n ! + 1 := dvd_trans ⟨r,hprod⟩ hd
  have hbu : b ∣ u := dvd_trans (dvd_mul_left b a) ⟨r,hprod⟩
  have hbx : b < x := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hbu) hx
  have htb : t < b := by
    by_contra! hbt
    have hbf := Nat.dvd_factorial hpr.2.pos (hbt.trans htn.le)
    exact hpr.2.not_dvd_one ((Nat.dvd_add_iff_right hbf).mpr (dvd_trans hbu hd))
  have hsplit : u = b * (a*r) := by change u = max p q * (min p q * r); rw [hprod]; ring
  refine ⟨b,a*r,htb.le,hbx,⟨a,mem_pairs.mpr ⟨hpr.1,hpr.2,hab,le_rfl,n,hdab⟩⟩,?_,hsplit⟩
  by_cases hr1 : r = 1
  · rw [hr1, mul_one]
    exact mem_union_right _ (mem_active (mem_pairs.mpr ⟨hpr.1,hpr.2,hab,hbx.le,n,hdab⟩)).1
  · have hdr : a*r ∣ u := ⟨b,by rw [mul_comm, ← hsplit]⟩
    have hrpos : 0 < r := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero,mul_zero] at hsplit; omega)
    exact mem_union_left _ (mem_hits.mpr ⟨lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdr) hx,
      ⟨one_lt_mul_of_lt_of_le hpr.1.one_lt hrpos, Nat.not_prime_mul hpr.1.ne_one hr1⟩,n,dvd_trans hdr hd⟩)


def wt (s : ℝ) (u : ℕ) : ℝ := 1 / (u : ℝ)^s

theorem wt_nonneg (s : ℝ) (u : ℕ) : 0 ≤ wt s u := by unfold wt; positivity

theorem weight_le_card {s : ℝ} (hs : 0 < s) (V : Finset ℕ) :
    ∑ u ∈ V, wt s u ≤ (V.card : ℝ) := by
  have hw (u : ℕ) : wt s u ≤ 1 := by
    rcases Nat.eq_zero_or_pos u with rfl|hu
    · simp [wt, Real.zero_rpow hs.ne']
    · exact one_div_le_one_div_of_le zero_lt_one
        (Real.one_le_rpow (by exact_mod_cast hu : (1:ℝ) ≤ u) hs.le) |>.trans_eq (by simp)
  simpa using sum_le_card_nsmul V (wt s) 1 (fun u _ => hw u)

theorem weight_le {s : ℝ} {t : ℕ} (hs : 0 < s) (h : TailBound s t) (x : ℕ) :
    ∑ u ∈ hits x, wt s u ≤ 2 * ((t ! : ℝ) + 2) + (active x).card := by
  let U := (range x).filter (fun q => t ≤ q ∧ Larger q)
  let V := hits x ∪ active x
  let big := (hits x).filter (fun u => ¬ u < t ! + 2)
  have hsmall : ∑ u ∈ (hits x).filter (fun u => u < t ! + 2), wt s u ≤ (t ! : ℝ) + 2 := by
    refine (weight_le_card hs _).trans ?_
    have hsub : (hits x).filter (fun u => u < t ! + 2) ⊆ range (t ! + 2) :=
      fun u hu => mem_range.mpr (mem_filter.mp hu).2
    simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  have hU : ∑ q ∈ U, wt s q ≤ 1 / 2 := by
    refine le_trans (le_add_of_nonneg_right ?_) (tail_sum h U (fun q hq => (mem_filter.mp hq).2))
    positivity
  have hV : ∑ v ∈ V, wt s v ≤ (∑ u ∈ hits x, wt s u) + (active x).card := by
    have hu := sum_union_inter (s₁ := hits x) (s₂ := active x) (f := wt s)
    have h0 := sum_nonneg (s := hits x ∩ active x) (fun u _ => wt_nonneg s u)
    unfold V
    linarith [weight_le_card hs (active x)]
  have hbig : ∑ u ∈ big, wt s u ≤ (∑ q ∈ U, wt s q) * ∑ v ∈ V, wt s v := by
    have split : ∀ u ∈ big, ∃ e ∈ U ×ˢ V, u = e.1 * e.2 := by
      intro u hu
      obtain ⟨hu',hl⟩ := mem_filter.mp hu
      obtain ⟨q,v,ht,hx,hq,hv,he⟩ := peel hu' (le_of_not_gt hl)
      exact ⟨(q,v),mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hx,ht,hq⟩,hv⟩,he⟩
    choose! f hf he using split
    have hinj : Set.InjOn f (big : Set ℕ) := by
      intro u hu v hv huv
      exact (he u hu).trans ((congrArg (fun e : ℕ × ℕ => e.1 * e.2) huv).trans (he v hv).symm)
    have hsub : big.image f ⊆ U ×ˢ V := by
      intro e he'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he'
      exact hf u hu
    calc
      _ ≤ ∑ e ∈ U ×ˢ V, wt s e.1 * wt s e.2 := by
        apply sum_le_sum_of_injOn f hinj hsub
        · intro u hu
          apply le_of_eq
          conv => lhs; rw [he u hu]
          simp [wt, Real.mul_rpow, one_div, mul_comm]
        · exact fun _ _ _ => mul_nonneg (wt_nonneg _ _) (wt_nonneg _ _)
      _ = _ := by rw [sum_product, sum_mul]; simp_rw [mul_sum]
  have hcombine := hbig.trans (mul_le_mul hU hV
    (sum_nonneg (fun _ _ => wt_nonneg _ _)) (by norm_num))
  have hpart := sum_filter_add_sum_filter_not (hits x) (fun u => u < t ! + 2) (wt s)
  unfold big at hcombine
  linarith

theorem count_le {s : ℝ} {t : ℕ} (hs : 0 < s) (h : TailBound s t) (x : ℕ) :
    A x ≤ (x : ℝ)^s * (2 * ((t ! : ℝ) + 2) + (active x).card) := by
  rw [A_eq]
  calc
    _ = ∑ _u ∈ hits x, (1 : ℝ) := by simp
    _ ≤ (x : ℝ)^s * ∑ u ∈ hits x, wt s u := by
      rw [mul_sum]
      apply sum_le_sum
      intro u hu
      obtain ⟨hxu,⟨hu',-⟩,-⟩ := mem_hits.mp hu
      have up : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
      rw [wt, ← mul_div_assoc, mul_one, le_div_iff₀ (Real.rpow_pos_of_pos up _), one_mul]
      exact Real.rpow_le_rpow up.le (by exact_mod_cast hxu.le) hs.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_le hs h x) (by positivity)


def Subpower (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, f x ≤ (x : ℝ)^ε

theorem target_iff_subpower : Target ↔ Subpower A := by
  constructor
  · rintro ⟨o,ho,h⟩ ε hε
    have ht : Tendsto o atTop (𝓝 0) := (isLittleO_one_iff ℝ).mp ho
    filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with x hx hx1
    exact (h x).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1)
      (le_of_lt (show o x < ε from hx)))
  · intro h
    let o (x : ℕ) := Real.logb x (max 1 (A x))
    refine ⟨o, (isLittleO_one_iff ℝ).mpr ?_, ?_⟩
    · apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [h (ε/2) (by positivity), eventually_ge_atTop 2] with x hx hx2
      have hxb : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
      have lo : 0 ≤ o x := Real.logb_nonneg hxb (le_max_left ..)
      have hi : o x ≤ ε/2 := (Real.logb_le_iff_le_rpow hxb (by positivity)).mpr
        (max_le (Real.one_le_rpow hxb.le (by positivity)) hx)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg lo]
      linarith
    · intro x
      by_cases hxb : (1 : ℝ) < x
      · exact le_trans (le_max_right 1 (A x))
          (Real.rpow_logb (zero_lt_one.trans hxb) hxb.ne' (by positivity)).symm.le
      · have hx : x ≤ 1 := by exact_mod_cast le_of_not_gt hxb
        have hempty : hits x = ∅ := by
          apply eq_empty_of_forall_notMem
          intro u hu
          obtain ⟨hu',⟨h1,-⟩,-⟩ := mem_hits.mp hu
          omega
        rw [A_eq x, hempty, card_empty, Nat.cast_zero]
        exact Real.rpow_nonneg (by positivity) _

theorem eventually_pow_ge (c r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℕ in atTop, c ≤ (x : ℝ)^r :=
  ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop c)

theorem target_dilated (h : Target) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℕ in atTop, 2 * A (y^2+1) ≤ (y : ℝ)^ε := by
  have ht : Tendsto (fun y : ℕ => y^2+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun y => by dsimp; nlinarith) tendsto_id
  filter_upwards [ht.eventually (target_iff_subpower.mp h (ε/6) (by positivity)),
    eventually_pow_ge 2 (ε/2) (by positivity), eventually_ge_atTop 2] with y hy h2 hy2
  have hy' : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hc : ((y^2+1 : ℕ) : ℝ) ≤ (y : ℝ)^3 := by
    exact_mod_cast (show y^2+1 ≤ y^3 by nlinarith [Nat.mul_le_mul_right (y^2) hy2])
  calc
    _ ≤ (y : ℝ)^(ε/2) * ((y^2+1 : ℕ) : ℝ)^(ε/6) :=
      mul_le_mul h2 hy (by rw [A_eq]; positivity) (by positivity)
    _ ≤ (y : ℝ)^(ε/2) * ((y : ℝ)^3)^(ε/6) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hc (by positivity))
        (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul hy'.le, ← Real.rpow_add hy']
      norm_num
      congr 1
      ring

theorem tail_of_subpower (h : Subpower fun y => ((active y).card : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∃ t, TailBound s t := by
  apply eventually_atTop.1
  filter_upwards [h (s/4) (by positivity), eventually_pow_ge 4 (s/2) (by positivity),
    eventually_ge_atTop 1] with y hy h4 hy1
  have hyp : (0 : ℝ) < y := by exact_mod_cast hy1
  calc
    _ ≤ (y : ℝ)^(s/2) * ((y : ℝ)^(s/4))^2 :=
      mul_le_mul h4 (pow_le_pow_left₀ (by positivity) hy _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hyp.le, ← Real.rpow_add hyp]
      norm_num
      congr 1
      ring

theorem support_iff : Target ↔ Subpower (fun y => ((active y).card : ℝ)) := by
  constructor
  · intro h ε hε
    filter_upwards [target_dilated h ε hε] with y hy using (active_le y).trans hy
  · intro h
    apply target_iff_subpower.mpr
    intro ε hε
    obtain ⟨t,ht⟩ := tail_of_subpower h (show 0 < ε/2 by positivity)
    filter_upwards [h (ε/4) (by positivity),
      eventually_pow_ge (2 * ((t ! : ℝ) + 2)) (ε/4) (by positivity),
      eventually_pow_ge 2 (ε/4) (by positivity), eventually_ge_atTop 1] with x hx hc h2 hx1
    have hxp : (0 : ℝ) < x := by exact_mod_cast hx1
    have hadd : 2 * ((t ! : ℝ) + 2) + (active x).card ≤ (x : ℝ)^(ε/4) * (x : ℝ)^(ε/4) := by
      nlinarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (x : ℝ)^(ε/4) by positivity)]
    calc
      _ ≤ _ := count_le (by positivity) ht x
      _ ≤ (x : ℝ)^(ε/2) * ((x : ℝ)^(ε/4) * (x : ℝ)^(ε/4)) :=
        mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hxp, ← Real.rpow_add hxp]
        congr 1
        ring

theorem clipped_refutes {δ : ℝ} (hδ : 0 < δ)
    (h : ∃ᶠ y : ℕ in atTop, ∃ (S : Finset ℕ) (L : ℕ), 0 < L ∧
      (S.card : ℝ) + L * (y : ℝ)^δ ≤ (clipped S y L : ℝ)) :
    ¬ Target := by
  intro ht
  obtain ⟨y,⟨S,L,hL,hc⟩,ha,hy⟩ :=
    (h.and_eventually ((target_dilated ht δ hδ).and (eventually_ge_atTop 1))).exists
  have hl : (0 : ℝ) < L := by exact_mod_cast hL
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hlt : A (y^2+1) < (y : ℝ)^δ := by linarith [Real.rpow_pos_of_pos hy' δ]
  exact (not_le_of_gt (add_lt_add_right (mul_lt_mul_of_pos_left hlt hl) _))
    (hc.trans (clipped_A S y L))

theorem square_witness : 25 ∈ hits 26 ∧ 25 ∉ hits 25 := by
  rw [mem_hits, mem_hits]
  exact ⟨⟨by decide, by decide, 4, by decide⟩, by omega⟩


theorem row_pairs {n y : ℕ} (R : Finset ℕ)
    (h : ∀ p ∈ R, p.Prime ∧ p ≤ y ∧ p ∣ n ! + 1) :
    R.card * (R.card - 1) ≤ 2 * (pairs y).card := by
  have hpq : ∀ p ∈ R, ∀ q ∈ R, p < q → (p,q) ∈ pairs y := by
    intro p hp q hq hlt
    obtain ⟨pp,-,dp⟩ := h p hp
    obtain ⟨pq,hle,dq⟩ := h q hq
    exact mem_pairs.mpr ⟨pp,pq,hlt.le,hle,n,
      ((Nat.coprime_primes pp pq).mpr hlt.ne).mul_dvd_of_dvd_of_dvd dp dq⟩
  have hsub : R.offDiag ⊆ pairs y ∪ (pairs y).image Prod.swap := by
    rintro ⟨p,q⟩ he
    obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp he
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact mem_union_left _ (hpq p hp q hq hlt)
    · exact mem_union_right _ (mem_image.mpr ⟨(q,p),hpq q hq p hp hlt,rfl⟩)
  rw [Nat.mul_sub, mul_one, ← offDiag_card, two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))

def wilsonQuotient (p : ℕ) : ℕ := ((p-1) ! + 1) / p

def wilsonPairs (x : ℕ) : Finset (ℕ × ℕ) :=
  ((primesTo x) ×ˢ (primesTo x)).filter fun e =>
    e.2 ∣ wilsonQuotient e.1 ∧ e.1 * e.2 < x

theorem wilson_spec {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ wilsonQuotient p) : p ≤ q ∧ p*q ∣ (p-1) ! + 1 := by
  have hwp : p ∣ (p-1) ! + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp, neg_add_cancel]
  have hprod : p*q ∣ (p-1) ! + 1 := by
    obtain ⟨d,hd⟩ := hd
    have he : p * wilsonQuotient p = (p-1) ! + 1 := Nat.mul_div_cancel' hwp
    exact ⟨d,by rw [← he, hd, mul_assoc]⟩
  refine ⟨?_,hprod⟩
  by_contra! hlt
  have hdq := Nat.dvd_factorial hq.pos (show q ≤ p-1 by omega)
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right hdq).mpr (dvd_trans (dvd_mul_left q p) hprod))

theorem wilson_le (x : ℕ) : ((wilsonPairs x).card : ℝ) ≤ A x := by
  have hsub : wilsonPairs x ⊆ pairs x := by
    rintro ⟨p,q⟩ h
    obtain ⟨hpq,hd,-⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨-,pp⟩ := mem_primesTo.mp hp
    obtain ⟨hq',pq⟩ := mem_primesTo.mp hq
    obtain ⟨hle,hm⟩ := wilson_spec pp pq hd
    exact mem_pairs.mpr ⟨pp,pq,hle,hq',p-1,hm⟩
  rw [A_eq]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun e : ℕ × ℕ => e.1 * e.2) _
    (pair_injection.mono (show (wilsonPairs x : Set (ℕ × ℕ)) ⊆ (pairs x : Set (ℕ × ℕ)) from hsub))
  rintro ⟨p,q⟩ h
  obtain ⟨pp,pq,-,-,hw⟩ := mem_pairs.mp (hsub h)
  exact mem_hits.mpr ⟨(mem_filter.mp h).2.2,⟨one_lt_mul_of_lt_of_le pp.one_lt pq.one_lt.le,
    Nat.not_prime_mul pp.ne_one pq.ne_one⟩,hw⟩

theorem wilson_refutes {δ : ℝ} (hδ : 0 < δ)
    (h : ∃ᶠ x : ℕ in atTop, (x : ℝ)^δ ≤ ((wilsonPairs x).card : ℝ)) :
    ¬ Target := by
  intro ht
  obtain ⟨x,hx,ha,h2⟩ := (h.and_eventually
    ((target_iff_subpower.mp ht (δ/2) (by positivity)).and (eventually_ge_atTop 2))).exists
  have hlt : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  exact (not_le_of_gt (Real.strictMono_rpow_of_base_gt_one hlt (show δ/2 < δ by linarith)))
    (hx.trans ((wilson_le x).trans ha))

theorem wilson_example : wilsonQuotient 11 = 329891 ∧ (329891 : ℕ).Prime ∧
    11^4 < wilsonQuotient 11 := by
  rw [show wilsonQuotient 11 = 329891 by decide]
  norm_num


def mask (S : Finset ℕ) := ∏ p ∈ S, p

def marked (y : ℕ) (S : Finset ℕ) :=
  (primesTo y).filter fun q => ∃ n : ℕ,
    1 < Nat.gcd (mask S) (n ! + 1) ∧ q ∣ (n ! + 1) / Nat.gcd (mask S) (n ! + 1)

theorem dvd_mask {S : Finset ℕ} {y p : ℕ} (hS : S ⊆ primesTo y) (hp : p.Prime) :
    p ∣ mask S ↔ p ∈ S := by
  induction S using Finset.induction_on with
  | empty => simp [mask, hp.not_dvd_one]
  | @insert a S ha ih =>
    have hpa := (mem_primesTo.mp (hS (mem_insert_self ..))).2
    have hs : S ⊆ primesTo y := (subset_insert ..).trans hS
    rw [show mask (insert a S) = a * mask S from prod_insert ha, hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp hpa, ih hs, mem_insert]

theorem mask_sqfree {S : Finset ℕ} {y q : ℕ} (hS : S ⊆ primesTo y) (hq : q.Prime) :
    ¬ q^2 ∣ mask S := by
  intro hd
  have hm := (dvd_mask hS hq).mp (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd)
  rw [sq, show mask S = q * mask (S.erase q) from (mul_prod_erase S id hm).symm] at hd
  have hq' := (dvd_mask ((erase_subset q S).trans hS) hq).mp
    (Nat.dvd_of_mul_dvd_mul_left hq.pos hd)
  exact (notMem_erase q S) hq'

def share (p q : ℕ) := ∃ n, p*q ∣ n ! + 1

theorem share.symm {p q : ℕ} (h : share p q) : share q p := by
  simpa only [share, mul_comm q p] using h

theorem marked_iff {S : Finset ℕ} {y q : ℕ} (hS : S ⊆ primesTo y) :
    q ∈ marked y S ↔ q ∈ primesTo y ∧
      ∃ p ∈ S, share p q ∧ (q ∉ S ∨ p = q) := by
  rw [marked, mem_filter]
  refine and_congr_right fun hq => ?_
  have hqp := (mem_primesTo.mp hq).2
  constructor
  · rintro ⟨n,hg,hdiv⟩
    let g := Nat.gcd (mask S) (n ! + 1)
    have hgf : g ∣ n ! + 1 := Nat.gcd_dvd_right ..
    have hgm : g ∣ mask S := Nat.gcd_dvd_left ..
    have hprod : g*q ∣ n ! + 1 := (Nat.dvd_div_iff_mul_dvd hgf).mp hdiv
    by_cases hmem : q ∈ S
    · have hqg : q ∣ g := Nat.dvd_gcd ((dvd_mask hS hqp).mpr hmem)
        (dvd_trans (dvd_mul_left q g) hprod)
      exact ⟨q,hmem,⟨n,dvd_trans (Nat.mul_dvd_mul_right hqg q) hprod⟩,Or.inr rfl⟩
    · obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (show g ≠ 1 from ne_of_gt hg)
      exact ⟨p,(dvd_mask hS hp).mp (dvd_trans hpg hgm),
        ⟨n,dvd_trans (Nat.mul_dvd_mul_right hpg q) hprod⟩,Or.inl hmem⟩
  · rintro ⟨p,hp,⟨n,hd⟩,he⟩
    let g := Nat.gcd (mask S) (n ! + 1)
    have hpp := (mem_primesTo.mp (hS hp)).2
    have hpg : p ∣ g := Nat.dvd_gcd ((dvd_mask hS hpp).mpr hp)
      (dvd_trans (dvd_mul_right p q) hd)
    have hgf : g ∣ n ! + 1 := Nat.gcd_dvd_right ..
    have hgm : g ∣ mask S := Nat.gcd_dvd_left ..
    have hgp : 0 < g := Nat.gcd_pos_of_pos_right _ (by positivity)
    refine ⟨n,lt_of_lt_of_le hpp.one_lt (Nat.le_of_dvd hgp hpg),?_⟩
    have hsplit : g * ((n ! + 1)/g) = n ! + 1 := Nat.mul_div_cancel' hgf
    by_contra hn
    have hc : q.Coprime ((n ! + 1)/g) := hqp.coprime_iff_not_dvd.mpr hn
    rcases he with he | rfl
    · have hqf := dvd_trans (dvd_mul_left q p) hd
      exact he ((dvd_mask hS hqp).mp (dvd_trans (hc.dvd_of_dvd_mul_right
        (hsplit.symm ▸ hqf : q ∣ g * ((n ! + 1)/g))) hgm))
    · have hsq := (hc.pow_left 2).dvd_of_dvd_mul_right
        (show p^2 ∣ g * ((n ! + 1)/g) by rw [hsplit,sq]; exact hd)
      exact mask_sqfree hS hpp (dvd_trans hsq hgm)

theorem marked_image {S : Finset ℕ} {y : ℕ} (hS : S ⊆ primesTo y) :
    marked y S ⊆ (pairs y).image (fun e => if e.1 ∈ S then e.2 else e.1) := by
  intro q hq
  obtain ⟨hq,p,hp,hpq,he⟩ := (marked_iff hS).mp hq
  obtain ⟨hpy,hpp⟩ := mem_primesTo.mp (hS hp)
  obtain ⟨hqy,hqp⟩ := mem_primesTo.mp hq
  rcases le_or_gt p q with hle|hlt
  · exact mem_image.mpr ⟨(p,q),mem_pairs.mpr ⟨hpp,hqp,hle,hqy,hpq⟩,by simp [hp]⟩
  · have hn := he.resolve_right hlt.ne'
    exact mem_image.mpr ⟨(q,p),mem_pairs.mpr ⟨hqp,hpp,hlt.le,hpy,hpq.symm⟩,by simp [hn]⟩

theorem marked_le {S : Finset ℕ} {y : ℕ} (hS : S ⊆ primesTo y) :
    (marked y S).card ≤ (pairs y).card :=
  (card_le_card (marked_image hS)).trans card_image_le

theorem marked_active {S : Finset ℕ} {y : ℕ} (hS : S ⊆ primesTo y) :
    marked y S ⊆ active y := by
  intro q hq
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp (marked_image hS hq)
  split
  · exact (mem_active hab).2
  · exact (mem_active hab).1


theorem active_partner {q y : ℕ} (h : q ∈ active y) :
    q ∈ primesTo y ∧ ∃ p ∈ primesTo y, share p q := by
  rcases mem_union.mp h with h | h
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb,hle,hy,hw⟩ := mem_pairs.mp hab
    exact ⟨mem_primesTo.mpr ⟨hle.trans hy,ha⟩,b,mem_primesTo.mpr ⟨hy,hb⟩,share.symm hw⟩
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb,hle,hy,hw⟩ := mem_pairs.mp hab
    exact ⟨mem_primesTo.mpr ⟨hy,hb⟩,a,mem_primesTo.mpr ⟨hle.trans hy,ha⟩,hw⟩

theorem cover (y : ℕ) : ∃ S ⊆ primesTo y,
    active y = marked y S ∪ marked y (primesTo y \ S) := by
  let independent := fun S : Finset ℕ => ∀ p ∈ S, ∀ q ∈ S, share p q → p = q
  let choices := (primesTo y).powerset.filter independent
  have hn : choices.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ h => False.elim (notMem_empty _ h)⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image choices Finset.card hn
  obtain ⟨hs,hind⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hs
  have hother : primesTo y \ S ⊆ primesTo y := sdiff_subset
  refine ⟨S,hsub,Subset.antisymm ?_ (union_subset (marked_active hsub) (marked_active hother))⟩
  intro q hq
  obtain ⟨hq',p,hp,hpq⟩ := active_partner hq
  by_cases hmem : q ∈ S
  · by_cases hpS : p ∈ S
    · exact mem_union_left _ ((marked_iff hsub).mpr
        ⟨hq',p,hpS,hpq,Or.inr (hind p hpS q hmem hpq)⟩)
    · exact mem_union_right _ ((marked_iff hother).mpr
        ⟨hq',p,mem_sdiff.mpr ⟨hp,hpS⟩,hpq,Or.inl (fun h => (mem_sdiff.mp h).2 hmem)⟩)
  · apply mem_union_left
    apply (marked_iff hsub).mpr
    refine ⟨hq',?_⟩
    by_contra hnone
    have hg : independent (insert q S) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
      · rfl
      · exact False.elim (hnone ⟨b,hbS,hab.symm,Or.inl hmem⟩)
      · exact False.elim (hnone ⟨a,haS,hab,Or.inl hmem⟩)
      · exact hind a haS b hbS hab
    have hin : insert q S ∈ choices := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hq' hsub),hg⟩
    exact (not_le_of_gt (card_lt_card (ssubset_insert hmem))) (hmax _ hin)

theorem marked_iff_target : Target ↔ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y : ℕ in atTop, ∀ S ⊆ primesTo y, ((marked y S).card : ℝ) ≤ (y : ℝ)^ε := by
  rw [support_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with y hy S hS
    exact (Nat.cast_le.mpr (card_le_card (marked_active hS))).trans hy
  · intro h ε hε
    filter_upwards [h (ε/2) (by positivity), eventually_pow_ge 2 (ε/2) (by positivity),
      eventually_ge_atTop 1] with y hy h2 hy1
    have hyp : (0 : ℝ) < y := by exact_mod_cast hy1
    obtain ⟨S,hS,he⟩ := cover y
    have hc := (Nat.cast_le (α := ℝ)).mpr (card_union_le (marked y S) (marked y (primesTo y \ S)))
    rw [Nat.cast_add, ← he] at hc
    exact hc.trans ((add_le_add (hy S hS) (hy _ sdiff_subset)).trans (by
      rw [← two_mul]
      exact (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (y : ℝ)^(ε/2))).trans_eq
        (by rw [← Real.rpow_add hyp, add_halves])))


def digitSide (y j : ℕ) (b : Bool) : Finset ℕ :=
  (primesTo y).filter (fun p => p.testBit j = b)

def digitHits (y j : ℕ) :=
  marked y (digitSide y j false) ∪ marked y (digitSide y j true)

theorem digit_cover {y k : ℕ} (hk : 0 < k) (hle : y < 2^k) :
    active y = (range k).biUnion (digitHits y) := by
  have side (j : ℕ) (b : Bool) : digitSide y j b ⊆ primesTo y := filter_subset _ _
  apply Subset.antisymm
  · intro q hq
    obtain ⟨hq',p,hp,hpq⟩ := active_partner hq
    have hex : ∃ j < k, p.testBit j ≠ q.testBit j ∨ p = q := by
      by_cases he : p = q
      · exact ⟨0,hk,Or.inr he⟩
      by_contra! hnone
      apply he
      apply Nat.eq_of_testBit_eq
      intro i
      rcases lt_or_ge i k with hi|hi
      · exact (hnone i hi).1
      · have hyi := hle.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
        rw [Nat.testBit_lt_two_pow (((mem_primesTo.mp hp).1).trans_lt hyi),
          Nat.testBit_lt_two_pow (((mem_primesTo.mp hq').1).trans_lt hyi)]
    obtain ⟨j,hj,hbits⟩ := hex
    have hm : q ∈ marked y (digitSide y j (p.testBit j)) := by
      refine (marked_iff (side _ _)).mpr ⟨hq',p,mem_filter.mpr ⟨hp,rfl⟩,hpq,?_⟩
      exact hbits.imp_left fun hn he => hn (mem_filter.mp he).2.symm
    refine mem_biUnion.mpr ⟨j,mem_range.mpr hj,?_⟩
    cases hb : p.testBit j
    · rw [hb] at hm
      exact mem_union_left _ hm
    · rw [hb] at hm
      exact mem_union_right _ hm
  · intro q hq
    obtain ⟨j,-,hj⟩ := mem_biUnion.mp hq
    exact union_subset (marked_active (side j false)) (marked_active (side j true)) hj

theorem log_cost {r : ℝ} (hr : 0 < r) :
    ∀ᶠ y : ℕ in atTop, 2 * ((Nat.log 2 y : ℝ) + 1) ≤ (y : ℝ)^r := by
  let d := r/2
  have hd : 0 < d := by unfold d; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_pow_ge (2 * (1 / (d * Real.log 2) + 1)) d hd,
    eventually_ge_atTop 1] with y hc hy
  have hyp : (0 : ℝ) < y := by exact_mod_cast hy
  have hp : (2 : ℝ) ^ Nat.log 2 y ≤ y := by
    exact_mod_cast Nat.pow_log_le_self 2 (show y ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have hlog : (Nat.log 2 y : ℝ) ≤ (1 / (d * Real.log 2)) * (y : ℝ)^d := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < d * Real.log 2)]
    have hb := (le_div_iff₀ hd).mp (Real.log_natCast_le_rpow_div y hd)
    nlinarith [mul_le_mul_of_nonneg_right hl hd.le]
  have h1 := Real.one_le_rpow (by exact_mod_cast hy : (1:ℝ) ≤ y) hd.le
  calc
    _ ≤ (2 * (1 / (d * Real.log 2) + 1)) * (y : ℝ)^d := by linarith
    _ ≤ (y : ℝ)^d * (y : ℝ)^d := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hyp, show d+d = r by unfold d; ring]

theorem digit_test : Target ↔ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y : ℕ in atTop, ∀ j ≤ Nat.log 2 y, ∀ b : Bool,
      ((marked y (digitSide y j b)).card : ℝ) ≤ (y : ℝ)^ε := by
  constructor
  · intro h ε hε
    filter_upwards [marked_iff_target.mp h ε hε] with y hy j _ b
    exact hy _ (filter_subset _ _)
  · intro h
    apply support_iff.mpr
    intro ε hε
    have he : 0 < ε/2 := by positivity
    filter_upwards [h _ he, log_cost he, eventually_ge_atTop 1] with y hy hc hy1
    let k := Nat.log 2 y + 1
    have hyp : (0 : ℝ) < y := by exact_mod_cast hy1
    have hj (j : ℕ) (hj : j ∈ range k) : ((digitHits y j).card : ℝ) ≤ 2 * (y : ℝ)^(ε/2) := by
      have hj' : j ≤ Nat.log 2 y := Nat.le_of_lt_succ (mem_range.mp hj)
      unfold digitHits
      apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
      rw [Nat.cast_add,two_mul]
      exact add_le_add (hy j hj' false) (hy j hj' true)
    have hcard : (active y).card ≤ ∑ j ∈ range k, (digitHits y j).card := by
      rw [digit_cover (show 0 < k by unfold k; omega) (Nat.lt_pow_succ_log_self (by decide) y)]
      exact card_biUnion_le
    calc
      _ ≤ ((∑ j ∈ range k, (digitHits y j).card : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      _ ≤ ∑ _j ∈ range k, 2 * (y : ℝ)^(ε/2) := by rw [Nat.cast_sum]; exact sum_le_sum hj
      _ = (2 * ((Nat.log 2 y : ℝ)+1)) * (y : ℝ)^(ε/2) := by
        simp only [sum_const,card_range,nsmul_eq_mul,k,Nat.cast_add,Nat.cast_one]
        ring
      _ ≤ (y : ℝ)^(ε/2) * (y : ℝ)^(ε/2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by rw [← Real.rpow_add hyp, add_halves]

end Erdos1073
