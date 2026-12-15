module
public import P.OneMatrixAction_M60378
public import P.WittLiftSubtractionCompatibility_M59692

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.normalized_valuation_condition
open MvPolynomial

section Endomorphism
variable {W : Type} [AddCommGroup W] (H : AddSubgroup W) {g : Module.End ℤ W}

theorem pow_preserves_coordinate_pair (hg : ∀ h ∈ H, g h ∈ H) (n : ℕ) {h : W} (hh : h ∈ H) : (g ^ n) h ∈ H := by
  induction n with
  | zero => simpa using hh
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hg _ ih

theorem aeval_endomorphism_mem_invariant_subgroup (hg : ∀ h ∈ H, g h ∈ H) (p : Polynomial ℤ) {h : W} (hh : h ∈ H) :
    Polynomial.aeval g p h ∈ H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact H.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact H.zsmul_mem (pow_preserves_coordinate_pair H hg n hh) a

theorem pow_apply_eq_of_fixed_1 {x : W} (h : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem pow_sub_sum_mem (hg : ∀ h ∈ H, g h ∈ H) {x c : W} (hx : g x - x - c ∈ H) (N : ℕ) :
    (g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c ∈ H := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (g ^ (N + 1)) x - x - ∑ i ∈ Finset.range (N + 1), (g ^ i) c =
        (g ^ N) (g x - x - c) + ((g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c) := by
      rw [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, map_sub, map_sub]
      abel
    rw [e]
    exact H.add_mem (pow_preserves_coordinate_pair H hg N hx) ih

theorem pow_sub_mem_of_periodic_point (hg : ∀ h ∈ H, g h ∈ H) {x x₀ c : W} (hx : g x - x - c ∈ H) (hx₀ : g x₀ - x₀ - c ∈ H)
    {N : ℕ} (hN : (g ^ N) x₀ = x₀) : (g ^ N) x - x ∈ H := by
  convert H.sub_mem (pow_sub_sum_mem H hg hx N) (pow_sub_sum_mem H hg hx₀ N) using 1
  rw [hN]
  abel

theorem pow_mul_sub_mem_of_pow_sub_mem (hg : ∀ h ∈ H, g h ∈ H) {x : W} {M : ℕ} (hx : (g ^ M) x - x ∈ H) (k : ℕ) :
    (g ^ (M * k)) x - x ∈ H := by
  have h := pow_sub_sum_mem H (fun h hh => pow_preserves_coordinate_pair H hg M hh) (x := x) (c := 0) (by simpa using hx) k
  simpa [← pow_mul] using h

theorem smul_mem_of_polynomial_relation (hg : ∀ h ∈ H, g h ∈ H) {Φ a b : Polynomial ℤ} {M : ℕ} {R : ℤ}
    (hab : a * Φ + b * (Polynomial.X ^ M - 1) = Polynomial.C R) {u : W} (h₁ : Polynomial.aeval g Φ u ∈ H)
    (h₂ : (g ^ M) u - u ∈ H) : R • u ∈ H := by
  have e := congrArg (fun p => Polynomial.aeval g p u) hab
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.algebraMap_end_apply] at e
  rw [← e]
  exact H.add_mem (aeval_endomorphism_mem_invariant_subgroup H hg a h₁) (by rw [← map_sub]; exact aeval_endomorphism_mem_invariant_subgroup H hg b h₂)

end Endomorphism

variable (S : SmoothHomogeneousPresentation)

theorem point_set_nonempty {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    {P : S.G.FieldValuedPoint K} {A : Set (S.G.FieldValuedPoint S.E)} (h : S.point_set_relation P A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  obtain ⟨o, -, ho⟩ := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P).interior_of_base_change
  apply ho
  have := h.2 (X o) 1 (isHomogeneous_X _ _) (by simp [hA])
  simpa using this

theorem arithmetic_action_inv_apply_1 (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.FieldValuedPoint S.E) : S.arithmeticAction_1 τ⁻¹ (S.arithmeticAction_1 τ p) = p := by
  rw [← Module.End.mul_apply, ← S.matrix_mul_action_eq_comp_apply, inv_mul_cancel, S.one_matrix_action, Module.End.one_apply]

theorem exists_normalized_integral_coordinates (O : ValuationSubring S.E) (a : S.G.FieldValuedPoint S.E) :
    S.Integral O a ↔ ∃ x, a.BaseChangeCompatibility x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, h_loc_13692, o, ho, wed_100⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at wed_100
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, wed_100, div_one]
    exact (O.valuation_le_one_iff _).2 (h_loc_13692 l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem arithmetic_action_preserves_witt_polynomials {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.FieldValuedPoint K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.binary_witt_polynomials P ↔ S.arithmeticAction_1 τ p ∈ S.binary_witt_polynomials P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.FieldValuedPoint S.E} (hb : b ∈ S.point_subgroup P) :
    S.arithmeticAction_1 τ b ∈ S.point_subgroup P := by
  rw [S.mem_point_subgroup_iff] at hb ⊢
  intro p hp
  have h1 : S.arithmeticAction_1 τ (S.arithmeticAction_1 τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.matrix_mul_action_eq_comp_apply, mul_inv_cancel, S.one_matrix_action, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end normalized_valuation_condition

open normalized_valuation_condition in
theorem normalized_valuation_condition_holds : normalized_valuation_condition := by
  intro hCE hSC derivation_mem_2 h_arg_7434 hGE h_loc_22470 projective_scalar_extension h_le_487 h_loc_15807 S K _ _ _ _ P h_arg_7972 hgen Γ₀ h_arg_8977 h_loc_17519 c hc c' hc'
  classical
  obtain ⟨hclosed, -⟩ := hSC S K P hgen
  obtain ⟨S₀, h_loc_5334⟩ := hCE S (S.point_subgroup P) hclosed
  obtain ⟨n₀, hn₀, h_arg_1150⟩ := h_loc_5334.exists_smul_mem_bounded_closure
  obtain ⟨h_arg_13370, -, h_arg_4574, -⟩ := h_loc_5334
  obtain ⟨F₁, hF₁, h_arg_14447, h_arg_5048⟩ := derivation_mem_2 S K P
  obtain ⟨F₂, hF₂, h_arg_12529⟩ := h_le_487 S K P hgen
  haveI := hF₁; haveI := hF₂
  obtain ⟨F, A, Φ, h_mem_1492, hF, hA, h_exists_65, hΦ, σ, hσ, hτ⟩ :=
    projective_scalar_extension S K P h_arg_7972 hgen Γ₀ h_arg_8977 h_loc_17519 (F₁ ⊔ F₂) inferInstance
  have h_loc_20612 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_left.trans h_mem_1492)
  have h_loc_16716 : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans h_mem_1492)
  have bracket_cartan_lowering : ∀ h ∈ S.point_subgroup P, S.arithmeticAction_1 σ h ∈ S.point_subgroup P := fun h hh =>
    arithmetic_action_preserves_witt_polynomials S P F₁.fixingSubgroup h_arg_14447 (h_loc_20612 hσ) hh
  have h_loc_3015 : Φ ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 : (0 : ℤ) = R := by simpa using h1
    exact hR h2.symm
  have hper : ∀ B ⊆ A, S.point_set_relation P B → ∃ M : ℕ, M ≠ 0 ∧ ∃ B' ⊆ B, S.point_set_relation P B' ∧
      ∀ t ∈ B', (S.arithmeticAction_1 σ ^ M) t - t ∈ S.point_subgroup P := by
    intro B hBA hB
    have hrel : ∀ t ∈ B, Polynomial.aeval (S.arithmeticAction_1 σ) (Φ * (Polynomial.X - Polynomial.C 1)) t ∈ S.point_subgroup P := by
      intro t ht
      have e : Polynomial.aeval (S.arithmeticAction_1 σ) (Polynomial.X - Polynomial.C 1 : Polynomial ℤ) t = S.arithmeticAction_1 σ t - t := by simp
      rw [map_mul, Module.End.mul_apply, e]
      exact ((hτ σ hσ).2 t (hBA ht)).2
    obtain ⟨j, c₀, hj, hB'⟩ := h_arg_12529 σ (h_loc_16716 hσ) _ (mul_ne_zero h_loc_3015 (Polynomial.X_sub_C_ne_zero 1)) B hB hrel
    obtain ⟨t₀, ht₀⟩ := point_set_nonempty S hB'
    obtain ⟨N, hN, h_arg_14696⟩ := S.exists_arithmetic_action_pow_fixed σ t₀
    refine ⟨j * N, mul_ne_zero hj hN, _, fun t ht => ht.1, hB', fun t ht => ?_⟩
    have h_ne_zero_181 : ∀ h ∈ S.point_subgroup P, (S.arithmeticAction_1 σ ^ j) h ∈ S.point_subgroup P := fun h hh => pow_preserves_coordinate_pair _ bracket_cartan_lowering j hh
    have hfix : ((S.arithmeticAction_1 σ ^ j) ^ N) t₀ = t₀ := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_apply_eq_of_fixed_1 h_arg_14696 j
    rw [pow_mul]
    exact pow_sub_mem_of_periodic_point _ h_ne_zero_181 ht.2 ht₀.2 hfix
  have h_loc_13670 : ∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, n • (S.arithmeticAction_1 τ t - t) = 0 := by
    intro t ht
    obtain ⟨n, hn, hnt⟩ := h_exists_65 t ht
    refine ⟨n, hn, fun τ hτ' => ?_⟩
    rw [smul_sub, ← map_nsmul, (hτ τ hτ').1 _ hnt, sub_self]
  let ord : (S.E ≃ₐ[S.k] S.E) → S.G.FieldValuedPoint S.E → ℕ := fun τ t =>
    addOrderOf (QuotientAddGroup.mk (s := S.point_subgroup P) (S.arithmeticAction_1 τ t - t))
  have h_exists_10 : ∀ t ∈ A, ∃ n : ℕ, ∀ τ ∈ F.fixingSubgroup, 0 < ord τ t ∧ ord τ t ≤ n := by
    intro t ht
    obtain ⟨n, hn, h⟩ := h_loc_13670 t ht
    refine ⟨n, fun τ hτ' => ?_⟩
    have hz : n • (QuotientAddGroup.mk (s := S.point_subgroup P) (S.arithmeticAction_1 τ t - t)) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, h τ hτ', QuotientAddGroup.mk_zero]
    exact ⟨IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hz⟩),
      addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_ne_zero hn) hz⟩
  have hmax : ∀ t ∈ A, ∃ τ ∈ F.fixingSubgroup, ∀ τ' ∈ F.fixingSubgroup, ord τ' t ≤ ord τ t := by
    intro t ht
    obtain ⟨n, hn⟩ := h_exists_10 t ht
    let V : Set ℕ := {m | ∃ τ ∈ F.fixingSubgroup, ord τ t = m}
    have eva_108 : V.Nonempty := ⟨_, 1, one_mem _, rfl⟩
    have hbdd : BddAbove V := ⟨n, by rintro _ ⟨τ, hτ', rfl⟩; exact (hn τ hτ').2⟩
    obtain ⟨τ, hτ', heq⟩ := Nat.sSup_mem eva_108 hbdd
    exact ⟨τ, hτ', fun τ' h_loc_20515 => heq ▸ le_csSup hbdd ⟨τ', h_loc_20515, rfl⟩⟩
  choose! h_loc_16032 h_arg_4312 h_arg_1343 using hmax
  obtain ⟨M₁, hM₁, A₁, h_le_7952, hA₁, h_arg_2599⟩ := hper A subset_rfl hA
  let A' : Set (S.G.FieldValuedPoint S.E) := (fun t => S.arithmeticAction_1 (h_loc_16032 t) t) '' A₁
  have h_le_2572 : A' ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hτ _ (h_arg_4312 t (h_le_7952 ht))).2 t (h_le_7952 ht)).1
  have hA' : S.point_set_relation P A' :=
    ⟨h_le_2572.trans hA.1, h_arg_5048 A₁ A' hA₁.2 fun p hp => ⟨h_loc_16032 p, h_loc_20612 (h_arg_4312 p (h_le_7952 hp)), p, hp, rfl⟩⟩
  obtain ⟨M₂, hM₂, A₂, h_arg_4161, hA₂, h_arg_14308⟩ := hper A' h_le_2572 hA'
  let A₃ : Set (S.G.FieldValuedPoint S.E) := {t ∈ A₁ | S.arithmeticAction_1 (h_loc_16032 t) t ∈ A₂}
  have h_loc_3071 : S.point_set_relation P A₃ := by
    refine ⟨fun t ht => hA.1 (h_le_7952 ht.1), h_arg_5048 A₂ A₃ hA₂.2 fun p hp => ?_⟩
    obtain ⟨s, hs, rfl⟩ := h_arg_4161 hp
    refine ⟨(h_loc_16032 s)⁻¹, h_loc_20612 (inv_mem (h_arg_4312 s (h_le_7952 hs))), ?_⟩
    rw [arithmetic_action_inv_apply_1]
    exact ⟨hs, hp⟩
  obtain ⟨a, b, R, hR, hab⟩ := hΦ (M₁ * M₂) (mul_ne_zero hM₁ hM₂)
  have h_loc_7275 : ∀ t ∈ A₃, R • (S.arithmeticAction_1 (h_loc_16032 t) t - t) ∈ S.point_subgroup P := by
    intro t ht
    have htA := h_le_7952 ht.1
    refine smul_mem_of_polynomial_relation _ bracket_cartan_lowering hab ((hτ _ (h_arg_4312 t htA)).2 t htA).2 ?_
    have h1 := pow_mul_sub_mem_of_pow_sub_mem _ bracket_cartan_lowering (h_arg_2599 t ht.1) M₂
    have h2 := pow_mul_sub_mem_of_pow_sub_mem _ bracket_cartan_lowering (h_arg_14308 _ ht.2) M₁
    rw [mul_comm M₂] at h2
    rw [map_sub]
    convert (S.point_subgroup P).sub_mem h2 h1 using 1
    abel
  have h_le_5527 : ∀ t ∈ A₃, ∀ τ ∈ F.fixingSubgroup, R.natAbs.factorial • (S.arithmeticAction_1 τ t - t) ∈ S.point_subgroup P := by
    intro t ht τ hτ'
    have htA := h_le_7952 ht.1
    have hdvd : ord (h_loc_16032 t) t ∣ R.natAbs := by
      refine Int.natCast_dvd.1 (addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_)
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
      exact h_loc_7275 t ht
    have hle := (h_arg_1343 t htA τ hτ').trans (Nat.le_of_dvd (Int.natAbs_pos.2 hR) hdvd)
    obtain ⟨n, hn⟩ := h_exists_10 t htA
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.1 (Nat.dvd_factorial (hn τ hτ').1 hle)
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨h_le_4594, h_exists_135⟩ := h_arg_7972
  obtain ⟨g, hg⟩ := h_arg_8977
  choose mem_of_compatible_ring_lift h_ne_zero_940 using fun γ : S.G.FieldValuedPoint S.E => (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep γ).interior_of_base_change
  let T : Finset S.E := T₃ ∪ h_le_4594.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (mem_of_compatible_ring_lift γ)
  have hint : ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → ∀ x : S.G.FieldValuedPoint S.E,
      (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Γ₀) → ∀ m : ℕ, S.Integral O (m • x) := by
    intro O h_loc_9731 x hx m
    have h_mem_1846 : ∀ t ∈ T₃, t ∈ O := fun t ht => h_loc_9731 t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
    have hT₄ : ∀ t ∈ h_le_4594, algebraMap S.k S.E t ∈ O := fun t ht =>
      h_loc_9731 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
    have h_mem_315 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (mem_of_compatible_ring_lift γ) ∈ O := fun γ hγ l =>
      h_loc_9731 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
    obtain ⟨H, -, hH, -, -⟩ := h_loc_22470 S O (hT₃ O h_mem_1846)
    have h_mem_668 : ∀ γ ∈ (g : Set (S.G.FieldValuedPoint S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((exists_normalized_integral_coordinates S O γ).2 ⟨_, HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep γ, mem_of_compatible_ring_lift γ, (h_ne_zero_940 γ).1, (h_ne_zero_940 γ).2, h_mem_315 γ hγ⟩)
    have h_loc_16471 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 h_mem_668
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (exists_normalized_integral_coordinates S O _).1 ((hH _).1 (h_loc_16471 hnx))
    have h_loc_7920 : S.Integral O x := (exists_normalized_integral_coordinates S O x).2 ⟨_, HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep x,
      h_exists_135 S.E O hT₄ n x _ y hn (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep x) hy ⟨o, ho, hyo, hyr⟩⟩
    exact (hH _).1 (H.nsmul_mem ((hH x).2 h_loc_7920) m)
  have hR' : n₀ * R.natAbs.factorial ≠ 0 := mul_ne_zero hn₀ (Nat.factorial_ne_zero _)
  have h_loc_6334 : S.ThetaRelationEmbedding P P := by
    refine h_loc_15807 _ hR' S K P hgen S₀ h_arg_13370 h_arg_4574 F hF T A₃ h_loc_3071 fun x hx => ⟨fun τ hτ' => ?_, fun O hO =>
      hint O hO x (h_exists_65 x (h_le_7952 hx.1)) _⟩
    rw [map_nsmul, ← smul_sub, mul_smul]
    exact h_arg_1150 _ (h_le_5527 x hx τ hτ')
  exact h_arg_7434 S K K P P hgen h_loc_6334 c hc c' hc'

end Corollaries_1.LogCotangent_1
