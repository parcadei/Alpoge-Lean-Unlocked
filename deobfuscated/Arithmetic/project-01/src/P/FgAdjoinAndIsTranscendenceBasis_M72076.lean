import P.WittCoordinateLiftWithExtraVar_M80623

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

section Truncated
variable {R : Type} [CommRing R]

private structure IsSubringPredicate (P : R → Prop) : Prop where
  one : P 1
  add : ∀ a b, P a → P b → P (a + b)
  neg : ∀ a, P a → P (-a)
  mul : ∀ a b, P a → P b → P (a * b)

variable {P : R → Prop} {h : R}

private lemma IsSubringPredicate.exists_bounded_local_ideal_expansion (hP : IsSubringPredicate P) : P 0 := by
  simpa using hP.add 1 (-1) hP.one (hP.neg 1 hP.one)

private lemma IsSubringPredicate.fg_adjoin_and_is_transcendence_basis (hP : IsSubringPredicate P) {a b : R} (ha : P a) (hb : P b) : P (a - b) := by
  rw [sub_eq_add_neg]
  exact hP.add _ _ ha (hP.neg _ hb)

private lemma IsSubringPredicate.power_series_condition_map (hP : IsSubringPredicate P) (z : ℤ) : P (z : R) := by
  refine Int.induction_on z ?_ ?_ ?_
  · rw [Int.cast_zero]
    exact hP.exists_bounded_local_ideal_expansion
  · intro i hi
    rw [Int.cast_add, Int.cast_one]
    exact hP.add _ _ hi hP.one
  · intro i hi
    rw [Int.cast_sub, Int.cast_one]
    exact hP.fg_adjoin_and_is_transcendence_basis hi hP.one

private lemma IsSubringPredicate.pow (hP : IsSubringPredicate P) {a : R} (ha : P a) : ∀ k : ℕ, P (a ^ k)
  | 0 => by
    rw [pow_zero]
    exact hP.one
  | k + 1 => by
    rw [pow_succ]
    exact hP.mul _ _ (hP.pow ha k) ha

private lemma IsSubringPredicate.exists_quadratic_remainder (hP : IsSubringPredicate P) (hh : P h) (a : ℤ) {q : R} (hq : P q) :
    ∀ k : ℕ, ∃ q', P q' ∧
      (1 + (a : R) * h + h ^ 2 * q) ^ k = 1 + (((k : ℤ) * a : ℤ) : R) * h + h ^ 2 * q'
  | 0 => ⟨0, hP.exists_bounded_local_ideal_expansion, by simp⟩
  | k + 1 => by
    obtain ⟨q', hq', e⟩ := hP.exists_quadratic_remainder hh a hq k
    have hx : P (1 + (a : R) * h + h ^ 2 * q) :=
      hP.add _ _ (hP.add _ _ hP.one (hP.mul _ _ (hP.power_series_condition_map a) hh)) (hP.mul _ _ (hP.pow hh 2) hq)
    refine ⟨q + (((k : ℤ) * a ^ 2 : ℤ) : R) + (((k : ℤ) * a : ℤ) : R) * h * q +
      q' * (1 + (a : R) * h + h ^ 2 * q), ?_, ?_⟩
    · exact hP.add _ _ (hP.add _ _ (hP.add _ _ hq (hP.power_series_condition_map _))
        (hP.mul _ _ (hP.mul _ _ (hP.power_series_condition_map _) hh) hq)) (hP.mul _ _ hq' hx)
    · rw [pow_succ, e]
      push_cast
      ring

private lemma IsSubringPredicate.exists_local_expansion_by_induction (hP : IsSubringPredicate P) (hh : P h) :
    ∀ k : ℕ, ∃ g, P g ∧ ∑ i ∈ Finset.range (k + 2), (-h) ^ i = 1 + ((-1 : ℤ) : R) * h + h ^ 2 * g
  | 0 => ⟨0, hP.exists_bounded_local_ideal_expansion, by simp [Finset.sum_range_succ]⟩
  | k + 1 => by
    obtain ⟨g, hg, e⟩ := hP.exists_local_expansion_by_induction hh k
    refine ⟨g + (-h) ^ k, hP.add _ _ hg (hP.pow (hP.neg _ hh) k), ?_⟩
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_range_succ, e]
    ring

private lemma IsSubringPredicate.exists_geometric_expansion_mod_sq (hP : IsSubringPredicate P) (hh : P h) (e : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c, P c ∧ (1 + h) ^ (-e).toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ e.toNat =
      1 - (e : R) * h + h ^ 2 * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨g, hg, h_loc_16674⟩ := hP.exists_local_expansion_by_induction hh k
  rw [h_loc_16674]
  rcases le_or_gt 0 e with he | he
  · rw [Int.toNat_eq_zero.2 (by omega), pow_zero, one_mul]
    obtain ⟨q, hq, eq⟩ := hP.exists_quadratic_remainder hh (-1) hg e.toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show ((e.toNat : ℤ) * -1 : ℤ) = -e by rw [Int.toNat_of_nonneg he]; ring]
    push_cast
    ring
  · rw [Int.toNat_eq_zero.2 he.le, pow_zero, mul_one,
      show (1 + h) = 1 + ((1 : ℤ) : R) * h + h ^ 2 * 0 by push_cast; ring]
    obtain ⟨q, hq, eq⟩ := hP.exists_quadratic_remainder hh 1 hP.exists_bounded_local_ideal_expansion (-e).toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show (((-e).toNat : ℤ) * 1 : ℤ) = -e by rw [Int.toNat_of_nonneg (by omega)]; ring]
    push_cast
    ring

end Truncated

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def GradedWittAction (Φ : ℤ → Submodule K S) (ω : (RelationTerm fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (Pol_101 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

variable {Φ : ℤ → Submodule K S} {ω : (RelationTerm fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (Pol_101 S fun _ : κ => m + 1)}

private lemma witt_zero_bound (γ : ℤ) : GradedWittAction (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma GradedWittAction.mono (hΦ : Monotone Φ) (ha : GradedWittAction Φ ω γ a) (h : γ' ≤ γ) :
    GradedWittAction Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma support_polynomial_top_coeff {o : κ} {j : ℕ} (hj : j < m + 1) :
    (exists_universal_support_polynomial p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : RelationTerm fun _ : κ => m + 1) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma universal_support_graded_action (bounded_field_representation_one : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : GradedWittAction Φ ω γ (exists_universal_support_polynomial p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [support_polynomial_top_coeff hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : RelationTerm fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using bounded_field_representation_one
  · exact zero_mem _

private lemma graded_witt_action_map_const {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    GradedWittAction Φ ω γ (WittVector.map (C : S →+* Pol_101 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

private lemma graded_witt_action_closed (hΦ : Monotone Φ) (bounded_field_representation_one : (1 : S) ∈ Φ 0)
    (log_height_add_le_of_finrank_le : ∀ γ (a b : WittVector p (Pol_101 S fun _ : κ => m + 1)), GradedWittAction Φ ω γ a → GradedWittAction Φ ω γ b →
      GradedWittAction Φ ω γ (a + b) ∧ GradedWittAction Φ ω γ (-a))
    (hmul : ∀ γ γ' (a b : WittVector p (Pol_101 S fun _ : κ => m + 1)), GradedWittAction Φ ω γ a →
      GradedWittAction Φ ω γ' b → GradedWittAction Φ ω (γ + γ') (a * b)) :
    IsSubringPredicate (GradedWittAction (p := p) Φ ω 0) where
  one := by
    have h := graded_witt_action_map_const (p := p) (Φ := Φ) (ω := ω) (γ := 0) (s := 1) fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using bounded_field_representation_one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    rwa [map_one] at h
  add := fun a b ha hb => (log_height_add_le_of_finrank_le 0 a b ha hb).1
  neg := fun a ha => (log_height_add_le_of_finrank_le 0 a a ha ha).2
  mul := fun a b ha hb => by
    have h := hmul 0 0 a b ha hb
    rwa [add_zero] at h

omit [Fact p.Prime] in
private lemma index_eq_finsupp_weight {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : Mat_100 fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : RelationTerm (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have wed_100 : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

end Graded

section idempotent_transform_condition
variable (p : ℕ) [Fact p.Prime] (m δ : ℕ) (K S : Type) [Field K] [CommRing S] [Algebra K S]

private def bounded_degree_values (u : WittVector p S) (a : ℤ) : Submodule K S :=
  if a < 0 then ⊥ else
    (witt_evaluation_submodule p K (m + 1) (fun _ : Unit => u) ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
      (LinearMap.mulLeft K (u.coeff 0 ^ (δ * a.toNat)))

end idempotent_transform_condition

theorem polynomial_atlas_condition_holds_3 : polynomial_atlas_condition_1 := by
  intro special_linear hSub hInv p _ m Γ δ n K S ι _ _ _ _ e u u₁ J I hΓ hδ hn hu
  classical
  intro M
  obtain ⟨hmono, bounded_field_representation_one, h_arg_8949, hgen, -⟩ := special_linear p K (m + 1) Unit S (fun _ => u)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have h_loc_16223 : u.coeff 0 ∈ witt_evaluation_submodule p K (m + 1) (fun _ : Unit => u) (1 / (p : ℝ) ^ m) := by
    refine hmono (le_of_eq ?_) (hgen () 0 (Nat.succ_pos m))
    rw [div_eq_div_iff (ne_of_gt (pow_pos hp _)) (ne_of_gt projection_intertwines_matrix)]
    push_cast
    ring
  have ten_101 : ∀ k : ℕ, u.coeff 0 ^ (δ * k) ∈
      witt_evaluation_submodule p K (m + 1) (fun _ : Unit => u) ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [zero_mul, pow_zero]
      exact hmono (by positivity) bounded_field_representation_one
    · rw [one_mul]
      induction k with
      | zero => simpa using bounded_field_representation_one
      | succ k ih =>
        rw [pow_succ]
        refine hmono (le_of_eq ?_) (h_arg_8949 _ _ _ _ ih h_loc_16223)
        push_cast
        ring
  let Φ := bounded_degree_values p m δ K S u
  have hΦ : Monotone Φ := by
    intro a b hab
    simp only [Φ, bounded_degree_values]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · intro s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hs ⊢
      have hle : a.toNat ≤ b.toNat := Int.toNat_le_toNat hab
      have he : δ * b.toNat = δ * (b.toNat - a.toNat) + δ * a.toNat := by
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [he, pow_add, mul_assoc]
      refine hmono (le_of_eq ?_) (h_arg_8949 _ _ _ _ (ten_101 _) hs)
      rw [Nat.cast_sub hle]
      ring
  have h_loc_5636 : (1 : S) ∈ Φ 0 := by
    simp only [Φ, bounded_degree_values, lt_irrefl, ↓reduceIte, Submodule.mem_comap, LinearMap.mulLeft_apply]
    simpa using bounded_field_representation_one
  have h_le_6296 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    simp only [Φ, bounded_degree_values] at hy hz ⊢
    split_ifs at hy with ha
    · rw [(Submodule.mem_bot K).1 hy, zero_mul]
      exact zero_mem _
    split_ifs at hz with hb
    · rw [(Submodule.mem_bot K).1 hz, mul_zero]
      exact zero_mem _
    rw [if_neg (by omega)]
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hy hz ⊢
    have he : δ * (a + b).toNat = δ * a.toNat + δ * b.toNat := by
      rw [Int.toNat_add (by omega) (by omega), mul_add]
    rw [he, pow_add]
    have h := h_arg_8949 _ _ _ _ hy hz
    rw [show u.coeff 0 ^ (δ * a.toNat) * u.coeff 0 ^ (δ * b.toNat) * (y * z) =
      u.coeff 0 ^ (δ * a.toNat) * y * (u.coeff 0 ^ (δ * b.toNat) * z) by ring]
    refine hmono (le_of_eq ?_) h
    rw [Int.toNat_add (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨log_height_add_le_of_finrank_le, h_loc_23942, hsub⟩ := hSub p m K S (Option ι) Φ
    (fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) hΦ h_loc_5636 h_le_6296
  have hP := graded_witt_action_closed (p := p) hΦ h_loc_5636 log_height_add_le_of_finrank_le h_loc_23942
  have hY : ∀ o, GradedWittAction (p := p) Φ (fun v : RelationTerm (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S o) :=
    fun o => universal_support_graded_action h_loc_5636 (fun _ => rfl) o
  set h : WittVector p (Pol_101 S fun _ : Option ι => m + 1) := (δ : WittVector p _) *
    WittVector.map (C : S →+* Pol_101 S fun _ : Option ι => m + 1) u₁ *
      exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none with h_loc_9194
  have hh : GradedWittAction (p := p) Φ (fun v : RelationTerm (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) ((Γ : ℤ) - 1) h := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [h_loc_9194, Nat.cast_zero, zero_mul, zero_mul]
      exact witt_zero_bound _
    · rw [h_loc_9194, Nat.cast_one, one_mul]
      have hu₁ : GradedWittAction (p := p) Φ (fun v : RelationTerm (fun _ : Option ι => m + 1) =>
          (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) (-1)
          (WittVector.map (C : S →+* Pol_101 S fun _ : Option ι => m + 1) u₁) :=
        graded_witt_action_map_const fun j hj => by
          have hcast : (-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ)))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
            push_cast
            ring
          simp only [Φ]
          rw [hcast]
          unfold bounded_degree_values
          rw [if_neg (Int.natCast_nonneg _).not_gt, Submodule.mem_comap, LinearMap.mulLeft_apply,
            Int.toNat_natCast, one_mul]
          exact hInv p m K S u u₁ hu j hj
      exact GradedWittAction.mono hΦ (h_loc_23942 _ _ _ _ hu₁ (hY none)) (by linarith)
  have log_height_linear_family := hh.mono hΦ (by omega : (0 : ℤ) ≤ (Γ : ℤ) - 1)
  have hη : ∀ o, GradedWittAction (p := p) Φ (fun v : RelationTerm (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (witt_coordinate_lift_with_extra_var p m u₁ e δ n o) := by
    intro o
    cases o with
    | none => exact hY none
    | some l =>
      obtain ⟨c, hc, hW⟩ := hP.exists_geometric_expansion_mod_sq log_height_linear_family (e l) hn
      have h_loc_20176 : witt_coordinate_lift_with_extra_var p m u₁ e δ n (some l) =
          (1 + exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l) +
            ((e l : ℤ) : WittVector p (Pol_101 S fun _ : Option ι => m + 1)) * h) *
            witt_power_term p h (-e l) n - 1 := rfl
      rw [h_loc_20176, witt_power_term, neg_neg, hW]
      set E : WittVector p (Pol_101 S fun _ : Option ι => m + 1) := Int.cast (e l) with hE
      have h_loc_5202 := hP.power_series_condition_map (e l)
      rw [← hE] at h_loc_5202
      rw [show (1 + exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l) + E * h) * (1 - E * h + h ^ 2 * c) - 1 =
        exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l) * (1 - E * h + h ^ 2 * c) +
          h * h * (c - E * E + E * h * c) by ring]
      have hT := hP.add _ _ (hP.fg_adjoin_and_is_transcendence_basis hP.one (hP.mul _ _ h_loc_5202 log_height_linear_family)) (hP.mul _ _ (hP.pow log_height_linear_family 2) hc)
      have hc' := hP.add _ _ (hP.fg_adjoin_and_is_transcendence_basis hc (hP.mul _ _ h_loc_5202 h_loc_5202)) (hP.mul _ _ (hP.mul _ _ h_loc_5202 log_height_linear_family) hc)
      have h1 := h_loc_23942 _ _ _ _ (hY (some l)) hT
      have h2 := h_loc_23942 _ _ _ _ (h_loc_23942 _ _ _ _ hh hh) hc'
      exact (log_height_add_le_of_finrank_le _ _ _ (GradedWittAction.mono hΦ h1 (by linarith)) (GradedWittAction.mono hΦ h2 (by linarith))).1
  have wed_100 := hsub (Option ι) (fun _ => (Γ : ℤ)) (witt_coordinate_lift_with_extra_var p m u₁ e δ n) hη J I
  have hv' : M ∈ Φ ((index p m Γ I : ℤ) - index p m Γ J) := by
    rw [index_eq_finsupp_weight (by omega) I, index_eq_finsupp_weight (by omega) J]
    exact wed_100
  have hnz : M ≠ 0 → 0 ≤ (index p m Γ I : ℤ) - index p m Γ J := by
    intro hM
    simp only [Φ, bounded_degree_values] at hv'
    split_ifs at hv' with hneg
    · exact absurd ((Submodule.mem_bot K).1 hv') hM
    · omega
  refine ⟨fun hM => by have := hnz hM; omega, fun a ha => ?_⟩
  by_cases hM : M = 0
  · rw [hM, mul_zero]
    exact zero_mem _
  have h0 := hnz hM
  have hle := hΦ (show (index p m Γ I : ℤ) - index p m Γ J ≤ (a : ℤ) by omega) hv'
  simp only [Φ, bounded_degree_values] at hle
  rw [if_neg (by omega), Submodule.mem_comap, LinearMap.mulLeft_apply, Int.toNat_natCast] at hle
  exact hle

end w_arith.FixedDegree_1
