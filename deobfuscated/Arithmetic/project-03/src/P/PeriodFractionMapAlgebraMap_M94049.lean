module
public import P.ExistsDenominatorOfPolynomialRelation_M24849
public import P.PeriodDerivationDiv_M85353
public import P.AlgebraMapMemPeriodRing_M19590
public import P.DetMemSubfield_M63980
public import P.ProdMemGraded_M67509
public import P.ExistsMultiplierMemLocalCutoff_M92152

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1 TensorProduct

variable {g M : ℕ}

theorem trdeg_localization_away {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {a : A} (ha : a ≠ 0) :
    Algebra.trdeg ℚ (Localization.Away a) = Algebra.trdeg ℚ A := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have := (faithfulSMul_iff_algebraMap_injective A (Localization.Away a)).2 (IsLocalization.injective _ hle)
  have : FaithfulSMul ℚ A := (faithfulSMul_iff_algebraMap_injective ℚ A).2 (algebraMap ℚ A).injective
  have := IsLocalization.isAlgebraic (Localization.Away a) (Submonoid.powers a)
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hle
  have h0 : Algebra.trdeg A (Localization.Away a) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq ℚ A (A := Localization.Away a), h0, add_zero]

theorem theta_relation_update_eq_zero {M : ℕ} (f : Frame g M) {i j : polynomial_grid g} (hij : i ≠ j) :
    combine_polynomial_indices (Function.update (fun s => theta_constant M (f s)) i (theta_constant M (f j))) = 0 := by
  rw [combine_polynomial_indices, holomorphic_subalgebra.complement_jacobian, Matrix.det_zero_of_row_eq hij]
  · simp
  · funext t
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hij.symm]

theorem mem_localization_range_iff {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)]
    {h : polynomial_index_space_1 g} (hh : h ∈ rational_polynomial_subalgebra g M)
    (hB : ∀ x : period_scalar_algebra g, x ∈ (algebraMap B (period_scalar_algebra g)).range ↔
      ∃ (m : ℕ) (F : polynomial_index_space_1 g), F ∈ rational_polynomial_subalgebra g M ∧ x * period_algebra_map g h ^ m = period_algebra_map g F)
    (f : Frame g M) (i : polynomial_grid g) (E : Derivation ℂ (period_scalar_algebra g) (period_scalar_algebra g))
    (hE : ∀ F : polynomial_index_space_1 g, E (period_algebra_map g F) =
      period_algebra_map g (combine_polynomial_indices (Function.update (fun s => theta_constant M (f s)) i F)))
    {x : period_scalar_algebra g} (hx : x ∈ (algebraMap B (period_scalar_algebra g)).range) :
    E x ∈ (algebraMap B (period_scalar_algebra g)).range := by
  obtain ⟨m, F, hF, hxF⟩ := (hB x).1 hx
  set J : polynomial_index_space_1 g → polynomial_index_space_1 g := fun G => combine_polynomial_indices (Function.update (fun s => theta_constant M (f s)) i G)
  have h1 := congrArg E hxF
  rw [Derivation.leibniz, Derivation.leibniz_pow, hE, hE, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul] at h1
  refine (hB _).2 ⟨m + m, J F * h ^ m - (m : polynomial_index_space_1 g) * F * h ^ (m - 1) * J h, ?_, ?_⟩
  · exact sub_mem (mul_mem (theta_update_mem_subalgebra hF f i) (pow_mem hh m))
      (mul_mem (mul_mem (mul_mem (Subalgebra.natCast_mem _ m) hF) (pow_mem hh _))
        (theta_update_mem_subalgebra hh f i))
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hxF]
    linear_combination period_algebra_map g h ^ m * h1

theorem localization_bound_of_clear_denominators {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] [Algebra ℚ B]
    (hinj : Function.Injective (algebraMap B (period_scalar_algebra g))) {h : polynomial_index_space_1 g} (hh : h ∈ rational_polynomial_subalgebra g M)
    (hh₀ : h ≠ 0) (hB : ∀ b : B, ∃ (m : ℕ) (F : polynomial_index_space_1 g), F ∈ rational_polynomial_subalgebra g M ∧
      algebraMap B (period_scalar_algebra g) b * period_algebra_map g h ^ m = period_algebra_map g F) :
    Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ (rational_polynomial_subalgebra g M) := by
  let h' : rational_polynomial_subalgebra g M := ⟨h, hh⟩
  have hh' : h' ≠ 0 := fun e => hh₀ (congrArg Subtype.val e)
  let φ : rational_polynomial_subalgebra g M →+* period_scalar_algebra g := (period_algebra_map g).toRingHom.comp (rational_polynomial_subalgebra g M).val.toRingHom
  have hφ : Function.Injective φ := period_algebra_map_injective.comp Subtype.val_injective
  have h_ne_zero_445 : φ h' ≠ 0 := (map_ne_zero_iff φ hφ).2 hh'
  have hunit : ∀ s : Submonoid.powers h', IsUnit (φ s) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow φ h' n).symm ▸ (h_ne_zero_445.isUnit.pow n)
  let L := Localization.Away h'
  let ψ : L →+* period_scalar_algebra g := IsLocalization.lift (M := Submonoid.powers h') hunit
  have hle : Submonoid.powers h' ≤ nonZeroDivisors (rational_polynomial_subalgebra g M) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh'
  have hL : Function.Injective (algebraMap (rational_polynomial_subalgebra g M) L) := IsLocalization.injective L hle
  have hψ : Function.Injective ψ := (IsLocalization.lift_injective_iff hunit).2 fun x y =>
    ⟨fun e => congrArg φ (hL e), fun e => congrArg _ (hφ e)⟩
  let psi_lift_eq_phi : L →ₐ[ℚ] period_scalar_algebra g := ψ.toRatAlgHom
  have hmem : ∀ b : B, (algebraMap B (period_scalar_algebra g)).toRatAlgHom b ∈ psi_lift_eq_phi.range := by
    intro b
    obtain ⟨m, F, hF, hbF⟩ := hB b
    let s : Submonoid.powers h' := ⟨h' ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' L (⟨F, hF⟩ : rational_polynomial_subalgebra g M) s, ?_⟩
    have hs := congrArg ψ (IsLocalization.mk'_spec L (⟨F, hF⟩ : rational_polynomial_subalgebra g M) s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hs
    have ten_101 : φ (s : rational_polynomial_subalgebra g M) = φ h' ^ m := map_pow φ h' m
    rw [ten_101] at hs
    refine mul_right_cancel₀ (pow_ne_zero m h_ne_zero_445) ?_
    exact hs.trans hbF.symm
  calc Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ psi_lift_eq_phi.range :=
        trdeg_le_of_injective (((algebraMap B (period_scalar_algebra g)).toRatAlgHom).codRestrict _ hmem)
          fun a b e => hinj (congrArg Subtype.val e)
    _ = Algebra.trdeg ℚ L := (AlgEquiv.ofInjective psi_lift_eq_phi hψ).trdeg_eq.symm
    _ = Algebra.trdeg ℚ (rational_polynomial_subalgebra g M) := trdeg_localization_away hh'

theorem localization_le_mul_nat {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) : localization_relation_of_weighted_sum_eq_zero K h ≤ localization_relation_of_weighted_sum_eq_zero K ((N : R) * h) := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  have e : (algebraMap R K h)⁻¹ = algebraMap R K (N : R) * (algebraMap R K ((N : R) * h))⁻¹ := by
    rw [map_mul, map_natCast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [SetLike.mem_coe, e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)

theorem exists_pow_mul_mem_localization {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) {t : K} (ht : t ∈ localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) : ∃ k : ℕ, t * (N : K) ^ k ∈ localization_relation_of_weighted_sum_eq_zero K h := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, ?_⟩
    have e : x * (N : K) ^ 1 = (algebraMap R K h)⁻¹ := by
      rw [hx, pow_one, map_mul, map_natCast, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [e]
    exact Algebra.subset_adjoin rfl
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : (x + z) * (N : K) ^ (k + l) = x * (N : K) ^ k * (N : K) ^ l + z * (N : K) ^ l * (N : K) ^ k := by
      ring
    have h_loc_4948 : (N : K) ∈ localization_relation_of_weighted_sum_eq_zero K h := by
      rw [← map_natCast (algebraMap R K)]
      exact Subalgebra.algebraMap_mem _ _
    rw [e]
    exact add_mem (mul_mem hk (pow_mem h_loc_4948 l)) (mul_mem hl (pow_mem h_loc_4948 k))
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : x * z * (N : K) ^ (k + l) = x * (N : K) ^ k * (z * (N : K) ^ l) := by ring
    rw [e]
    exact mul_mem hk hl

theorem period_fraction_map_algebra_map (F : polynomial_index_space_1 g) :
    period_fraction_map g (algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F) = period_algebra_map g F :=
  IsFractionRing.lift_algebraMap _ _

theorem period_algebra_map_sum {κ : Type} [Fintype κ] (n : κ → ℤ) (F : κ → polynomial_index_space_1 g) :
    period_fraction_map g (∑ i, (n i : relative_polynomial g) * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F i)) =
      period_algebra_map g (∑ i, (n i : polynomial_index_space_1 g) * F i) := by
  have e : (∑ i, (n i : relative_polynomial g) * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (F i)) =
      algebraMap (polynomial_index_space_1 g) (FractionRing (polynomial_index_space_1 g)) (∑ i, (n i : polynomial_index_space_1 g) * F i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    rfl
  exact (congrArg (period_fraction_map g) e).trans (IsFractionRing.lift_algebraMap _ _)

theorem period_map_smul (c : ℕ) (F : polynomial_index_space_1 g) :
    period_fraction_map g ((c : relative_polynomial g) * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F) = c * period_algebra_map g F := by
  have e : (c : relative_polynomial g) * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) F =
      algebraMap (polynomial_index_space_1 g) (FractionRing (polynomial_index_space_1 g)) ((c : polynomial_index_space_1 g) * F) := by
    rw [map_mul, map_natCast]
    rfl
  exact (congrArg (period_fraction_map g) e).trans ((IsFractionRing.lift_algebraMap _ _).trans (by simp))

theorem FramedConeData.finite_type_frame_algebra (T : FramedConeData g M) (N : ℕ) (k : Fin T.r) :
    Algebra.FiniteType ℤ (T.polynomial_level_index_type N k) := by
  have : Algebra.FiniteType ℤ T.cone.generated_field_subalgebra := inferInstance
  have : Algebra.FiniteType T.cone.generated_field_subalgebra (T.polynomial_level_index_type N k) := by
    unfold FramedConeData.polynomial_level_index_type localization_relation_of_weighted_sum_eq_zero
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  exact Algebra.FiniteType.trans (S := T.cone.generated_field_subalgebra) inferInstance inferInstance

theorem PeriodCoefficientAlgebra.period_algebra_localization_bound {c : ℕ} {B : Type} [CommRing B] [Algebra B (period_scalar_algebra g)] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] (hM : 0 < M) (h2 : 2 ∣ M) (ht : level_algebraic_relation_condition g M) (T : PeriodCoefficientAlgebra g M c B)
    {h : polynomial_index_space_1 g} (hh : h ∈ rational_polynomial_subalgebra g M) (hh₀ : h ≠ 0)
    (hB : ∀ x : period_scalar_algebra g, x ∈ (algebraMap B (period_scalar_algebra g)).range ↔
      ∃ (m : ℕ) (F : polynomial_index_space_1 g), F ∈ rational_polynomial_subalgebra g M ∧ x * period_algebra_map g h ^ m = period_algebra_map g F)
    (W : Frame g M → B) (hW : ∀ f, algebraMap B (period_scalar_algebra g) (W f) = period_algebra_map g (frame_index M f))
    (hlo_136 : Ideal.span (Set.range W) = ⊤) (P : GeneratingPointData B (Der_100 g M) g (period_scalar_of_rank_data_1 M))
    (hP : ∀ j f, P.deriv j f = period_coord_derivation j f) :
    coordinate_tuple_condition_1 B (period_scalar_of_rank_data_1 (g := g) M) ∧ ∀ a, P.is_admissible_coordinate a := by
  have hBK : Function.Injective (algebraMap B (period_scalar_algebra g)) := T.injective
  have : FaithfulSMul B (period_scalar_algebra g) := (faithfulSMul_iff_algebraMap_injective _ _).2 hBK
  have hW' : ∀ f : Frame g M, period_algebra_map g (frame_index M f) ∈ (algebraMap B (period_scalar_algebra g)).range :=
    fun f => ⟨W f, hW f⟩
  have h_loc_9423 : Algebra.trdeg ℚ B ≤ Fintype.card (polynomial_grid g) :=
    (localization_bound_of_clear_denominators hBK hh hh₀ fun b => (hB _).1 ⟨b, rfl⟩).trans ht
  have htc : ∀ a, Algebra.trdeg B (exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 (g := g) M) a) ≤ g := fun a =>
    chart_trdeg_le_of_finrank_bound (C := (M ^ 2) ^ g) (characteristic_ideal_ne_zero M) (fun m hm => by
      have := T.period_span_rank_le hM h2 hm
      rwa [mul_pow, mul_comm] at this) a
  have H : ∀ a, Algebra.Smooth B (exists_chart_for_parameter_fiber B (period_scalar_of_rank_data_1 (g := g) M) a) ∧ P.is_admissible_coordinate a := by
    intro a
    choose E hEF hlo_107 using fun (l : Frame g M) (i : polynomial_grid g) => T.frame_index_descent hM h2 hW' l i a
    refine P.smooth_chart_algebraicity (characteristic_ideal_ne_zero M) a (fun l s => T.null (l s)) W hlo_136
      (fun l i => (E l i).restrictScalars ℚ) ?_ ?_ (fun l i b => hlo_107 l i b) h_loc_9423 (htc a)
    · intro l i j
      simp only [Derivation.coe_restrictScalars, T.local_polynomial_eq, hEF]
      split_ifs with hij
      · subst hij
        rw [Function.update_eq_self, hW]
        rfl
      · rw [theta_relation_update_eq_zero l hij, map_zero]
    · intro l i b
      exact mem_localization_range_iff hh hB l i (E l i) (hEF l i) ⟨b, rfl⟩
  exact ⟨fun a => (H a).1, fun a => (H a).2⟩

theorem localized_lattice_descent {R K ι : Type} [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
    [Algebra R K] [Finite ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    (hs : coordinate_tuple_condition_1 (index_lattice (localization_relation_of_weighted_sum_eq_zero K h) K) y) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ N : ℕ, 0 < N → N₁ ∣ N → coordinate_tuple_condition_1 (localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) y := by
  classical
  have := Fintype.ofFinite ι
  have := (faithfulSMul_iff_algebraMap_injective (localization_relation_of_weighted_sum_eq_zero K h) K).2 fun a b e => Subtype.ext e
  have : Algebra.FiniteType R (localization_relation_of_weighted_sum_eq_zero K h) := by
    unfold localization_relation_of_weighted_sum_eq_zero
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : IsNoetherianRing (localization_relation_of_weighted_sum_eq_zero K h) := Algebra.FiniteType.isNoetherianRing R _
  have : IsScalarTower (localization_relation_of_weighted_sum_eq_zero K h) (index_lattice (localization_relation_of_weighted_sum_eq_zero K h) K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose a ha H using fun c => exists_localization_element (B := localization_relation_of_weighted_sum_eq_zero K h) (B' := index_lattice (localization_relation_of_weighted_sum_eq_zero K h) K)
    (Algebra.algebraMapSubmonoid (localization_relation_of_weighted_sum_eq_zero K h) (nonZeroDivisors ℤ)) y c (hs c)
  choose n hn hna using ha
  refine ⟨∏ c, (n c).natAbs, Finset.prod_pos fun c _ => Int.natAbs_pos.2 (nonZeroDivisors.ne_zero (hn c)), ?_⟩
  intro N hN hdvd c
  have hh' : algebraMap R K h ≠ 0 := (map_ne_zero_iff _ hinj).2 hh
  have analytic_extension_condition_14 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hle := localization_le_mul_nat (K := K) h analytic_extension_condition_14
  let _ : Algebra (localization_relation_of_weighted_sum_eq_zero K h) (localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (localization_relation_of_weighted_sum_eq_zero K h) (localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcoe : ∀ b : localization_relation_of_weighted_sum_eq_zero K h, ((algebraMap (localization_relation_of_weighted_sum_eq_zero K h) (localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) b : localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) : K) = b :=
    fun _ => rfl
  have h_le_634 : IsUnit (N : localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) := by
    have hmem : algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero K ((N : R) * h) :=
      mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (N : K) * (algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹) = 1
    rw [map_mul, map_natCast]
    field_simp
  have : IsLocalization (Submonoid.powers (N : localization_relation_of_weighted_sum_eq_zero K h)) (localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [map_pow, map_natCast]
      exact h_le_634.pow k
    · intro z
      obtain ⟨k, hk⟩ := exists_pow_mul_mem_localization h analytic_extension_condition_14 z.2
      refine ⟨(⟨_, hk⟩, ⟨(N : localization_relation_of_weighted_sum_eq_zero K h) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (z : K) * ((algebraMap (localization_relation_of_weighted_sum_eq_zero K h) (localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) ((N : localization_relation_of_weighted_sum_eq_zero K h) ^ k) : localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) : K) = _
      rw [hcoe]
      rfl
    · intro x z e
      exact ⟨1, by rw [(Subalgebra.inclusion_injective hle) e]⟩
  refine H c (Submonoid.powers (N : localization_relation_of_weighted_sum_eq_zero K h)) (localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) ?_
  rw [← hna c, eq_intCast, map_intCast]
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
    ((Finset.dvd_prod_of_mem (fun c => (n c).natAbs) (Finset.mem_univ c)).trans hdvd))
  have e : (N : localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) = (n c : localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) * (k : localization_relation_of_weighted_sum_eq_zero K ((N : R) * h)) := by
    have := congrArg (fun z : ℤ => (z : localization_relation_of_weighted_sum_eq_zero K ((N : R) * h))) hk
    push_cast at this
    exact this
  exact isUnit_of_mul_isUnit_left (e ▸ h_le_634)

namespace FramedConeData

variable (T : FramedConeData g M)

theorem period_condition_of_coordinate_derivations (hM : 0 < M) (h2 : 2 ∣ M) (ht : level_algebraic_relation_condition g M) {N : ℕ} (hN : 0 < N)
    (h : 2 * T.N₀ ∣ N) (k : Fin T.r)
    (P : GeneratingPointData (T.level_coordinate_type N k) (Der_100 g M) g (period_scalar_of_rank_data_1 M))
    (hP : ∀ j f, P.deriv j f = period_coord_derivation j f) :
    coordinate_tuple_condition_1 (T.level_coordinate_type N k) (period_scalar_of_rank_data_1 (g := g) M) ∧ ∀ a, P.is_admissible_coordinate a := by
  obtain ⟨integer_matrix_family_condition⟩ := T.nonempty_period_coefficient_algebra hN h k
  obtain ⟨n, -, hn⟩ := T.exists_integer_weights k
  set h₀ : polynomial_index_space_1 g := ∑ σ, (n σ : polynomial_index_space_1 g) * (rank_reindex_matrix M σ).1 with h_arg_12101
  have hρ : period_fraction_map g (T.ρ (T.ch k)) = period_algebra_map g h₀ := by
    rw [hn, h_arg_12101]
    exact period_algebra_map_sum n fun σ => (rank_reindex_matrix M σ).1
  have hh : h₀ ∈ rational_polynomial_subalgebra g M :=
    sum_mem fun σ _ => mul_mem (intCast_mem _ _) (rank_reindex_matrix M σ).2
  have hh₀ : h₀ ≠ 0 := by
    intro h0
    have h1 : T.ρ (T.ch k) = 0 := (period_fraction_map g).injective (by rw [hρ, h0, map_zero]; exact (map_zero (period_fraction_map g)).symm)
    apply T.denominator_ne_zero_1 hN k
    rw [FramedConeData.exists_denominator_of_polynomial_relation, Ideal.Quotient.eq_zero_iff_mem, ← T.evaluation_identity_1, RingHom.mem_ker, map_mul, h1, mul_zero]
  have hB : ∀ x : period_scalar_algebra g, x ∈ (algebraMap (T.level_coordinate_type N k) (period_scalar_algebra g)).range ↔
      ∃ (m : ℕ) (F : polynomial_index_space_1 g), F ∈ rational_polynomial_subalgebra g M ∧ x * period_algebra_map g h₀ ^ m = period_algebra_map g F := by
    intro x
    rw [← hρ, ← T.clear_period_character_denominator hN k]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hc : (T.c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 T.constant_coeff_pos_of_quadratic.ne'
  let W : Frame g M → T.level_coordinate_type N k := fun f => algebraMap ℚ (T.level_coordinate_type N k) (T.c : ℚ)⁻¹ *
    algebraMap (T.polynomial_level_index_type N k) (T.level_coordinate_type N k)
      (algebraMap T.cone.generated_field_subalgebra (T.polynomial_level_index_type N k) (T.cone.coordinate_ring_quotient_mk (T.cone.W (T.frame_equiv.symm f))))
  have hW : ∀ f, algebraMap (T.level_coordinate_type N k) (period_scalar_algebra g) (W f) = period_algebra_map g (frame_index M f) := by
    intro f
    have e : algebraMap (T.level_coordinate_type N k) (period_scalar_algebra g) (W f) = algebraMap ℚ (period_scalar_algebra g) (T.c : ℚ)⁻¹ *
        algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.cone.W (T.frame_equiv.symm f))) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h_le_8713 : (T.c : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 T.constant_coeff_pos_of_quadratic.ne'
    rw [e, T.map_coordinate_eq_period_fraction, T.map_cone_weight, Equiv.apply_symm_apply, period_map_smul, map_inv₀, map_natCast,
      ← mul_assoc, inv_mul_cancel₀ h_le_8713, one_mul]
  have hlo_136 : Ideal.span (Set.range W) = ⊤ := by
    have h1 := congrArg (Ideal.map (algebraMap (T.polynomial_level_index_type N k) (T.level_coordinate_type N k)))
      (T.coordinate_polynomial_span_eq_top hN ((dvd_mul_left T.N₀ 2).trans h) k)
    rw [Ideal.map_span, Ideal.map_top] at h1
    rw [eq_top_iff, ← h1, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    have e : algebraMap (T.polynomial_level_index_type N k) (T.level_coordinate_type N k)
        (algebraMap T.cone.generated_field_subalgebra (T.polynomial_level_index_type N k) (T.cone.coordinate_ring_quotient_mk (T.cone.W φ))) =
        algebraMap ℚ (T.level_coordinate_type N k) (T.c : ℚ) * W (T.frame_equiv φ) := by
      simp only [W, Equiv.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have := T.finite_type_frame_algebra N k
  exact integer_matrix_family_condition.period_algebra_localization_bound hM h2 ht hh hh₀ hB W hW hlo_136 P hP

theorem period_scalar_algebra_condition (hM : 0 < M) (h2 : 2 ∣ M) (ht : level_algebraic_relation_condition g M) :
    ∃ N : ℕ, 0 < N ∧ 2 * T.N₀ ∣ N ∧ ∀ k : Fin T.r, coordinate_tuple_condition_1 (T.polynomial_level_index_type N k) (period_scalar_of_rank_data_1 (g := g) M) := by
  have hN₀ : 0 < 2 * T.N₀ := Nat.mul_pos two_pos T.initial_index_pos
  have hR : ∀ k, coordinate_tuple_condition_1 (T.level_coordinate_type (2 * T.N₀) k) (period_scalar_of_rank_data_1 (g := g) M) := fun k => by
    obtain ⟨integer_matrix_family_condition⟩ := T.nonempty_period_coefficient_algebra hN₀ dvd_rfl k
    obtain ⟨P, hP, -⟩ := integer_matrix_family_condition.exists_period_derivation_model hM h2
    exact (T.period_condition_of_coordinate_derivations hM h2 ht hN₀ dvd_rfl k P hP).1
  choose N₁ hN₁ H using fun k => localized_lattice_descent (R := T.cone.generated_field_subalgebra) T.polynomial_algebra_map_injective
    (T.denominator_ne_zero_1 hN₀ k) (hR k)
  have height_bound_prod : 0 < ∏ l, N₁ l := Finset.prod_pos fun l _ => hN₁ l
  refine ⟨(∏ l, N₁ l) * (2 * T.N₀), Nat.mul_pos height_bound_prod hN₀, dvd_mul_left _ _, fun k => ?_⟩
  have e : T.exists_denominator_of_polynomial_relation ((∏ l, N₁ l) * (2 * T.N₀)) k =
      ((∏ l, N₁ l : ℕ) : T.cone.generated_field_subalgebra) * T.exists_denominator_of_polynomial_relation (2 * T.N₀) k := by
    simp only [FramedConeData.exists_denominator_of_polynomial_relation, Nat.cast_mul, mul_assoc, map_mul]
    congr 1
  show coordinate_tuple_condition_1 (localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation _ k)) _
  rw [e]
  exact H k _ height_bound_prod (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

end FramedConeData

end w_arith.AbelianHeights_1
