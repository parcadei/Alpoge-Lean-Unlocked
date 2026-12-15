module
public import P.PolynomialBoundCondition_M10082

public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1

variable {A B K ι ν : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] {g : ℕ}

include B M in
private theorem is_unit_of_mem_denominators {s : A} (hs : s ∈ M) : IsUnit (algebraMap A K s) := by
  rw [IsScalarTower.algebraMap_apply A B K]
  exact (IsLocalization.map_units B ⟨s, hs⟩).map _

include M in
private theorem derivation_vanishes_on_base_field (D : Derivation A K K) (b : B) :
    D (algebraMap B K b) = 0 := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M b
  have h' := congrArg (fun x => D (algebraMap B K x)) h
  simp only [map_mul, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap,
    Derivation.leibniz, smul_eq_mul, mul_zero, zero_add] at h'
  exact ((is_unit_of_mem_denominators (B := B) M s.2).mul_right_eq_zero).mp h'

private def change_derivation_base (D : Derivation A K K) : Derivation B K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun b f => by
        rw [Algebra.smul_def, Derivation.leibniz, derivation_vanishes_on_base_field M, smul_zero,
          add_zero, RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    fun f f' => D.leibniz f f'

private theorem derivation_base_change_apply (D : Derivation A K K) (f : K) :
    change_derivation_base (B := B) M D f = D f :=
  rfl

private theorem cutoff_estimate_le_restrict_scalars (y : ι → K) (m : ℕ) :
    local_sq_error_cutoff_estimate A y m ≤ (local_sq_error_cutoff_estimate B y m).restrictScalars A := by
  rw [local_sq_error_cutoff_estimate, local_sq_error_cutoff_estimate, Submodule.span_pow, Submodule.span_pow]
  exact Submodule.span_le_restrictScalars A B _

private theorem chart_le_restrict_scalars (y : ι → K) (c : ι) :
    exists_chart_for_parameter_fiber A y c ≤ (exists_chart_for_parameter_fiber B y c).restrictScalars A :=
  Algebra.adjoin_le <| Set.range_subset_iff.2 fun a =>
    (Subalgebra.mem_restrictScalars A).2 (div_coordinate_mem_chart_1 y a c)

private theorem exists_chart_denominator_1 (y : ι → K) (c : ι) {t : K} (ht : t ∈ exists_chart_for_parameter_fiber B y c) :
    ∃ s ∈ M, algebraMap A K s * t ∈ exists_chart_for_parameter_fiber A y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, M.one_mem, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap b =>
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M b
    refine ⟨s, s.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', M.mul_mem hs hs', ?_⟩
    convert add_mem (mul_mem (Subalgebra.algebraMap_mem (exists_chart_for_parameter_fiber A y c) s') h)
      (mul_mem (Subalgebra.algebraMap_mem _ s) h') using 1
    rw [map_mul]
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', M.mul_mem hs hs', ?_⟩
    convert mul_mem h h' using 1
    rw [map_mul]
    ring

private theorem exists_common_chart_denominator {α : Type} [Finite α] (y : ι → K) (c : ι)
    {f : α → K} (hf : ∀ i, f i ∈ exists_chart_for_parameter_fiber B y c) :
    ∃ s ∈ M, ∀ i, algebraMap A K s * f i ∈ exists_chart_for_parameter_fiber A y c := by
  have := Fintype.ofFinite α
  choose s hs h using fun i => exists_chart_denominator_1 M y c (hf i)
  refine ⟨∏ i, s i, prod_mem fun i _ => hs i, fun i => ?_⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  rw [hr, map_mul, mul_comm (algebraMap A K (s i)), mul_assoc]
  exact mul_mem (Subalgebra.algebraMap_mem _ r) (h i)

omit [IsLocalization M B] in
private def chart_inclusion (y : ι → K) (c : ι) : exists_chart_for_parameter_fiber A y c →+* exists_chart_for_parameter_fiber B y c :=
  RingHom.codRestrict (exists_chart_for_parameter_fiber A y c).val.toRingHom (exists_chart_for_parameter_fiber B y c) fun t =>
    (Subalgebra.mem_restrictScalars A).1 (chart_le_restrict_scalars y c t.2)

variable {y : ι → K}

private def base_change_generating_points (P : GeneratingPointData A ν g y) : GeneratingPointData B ν g y where
  deriv j := change_derivation_base M (P.deriv j)
  index_eq := P.index_eq
  volume := P.volume
  minor E := algebraMap A B (P.minor E)
  matrix_strict_bound E := by rw [← IsScalarTower.algebraMap_apply, P.matrix_strict_bound]
  ideal_matrix_eq := by
    change Ideal.span (Set.range (algebraMap A B ∘ P.minor)) = ⊤
    rw [Set.range_comp, ← Ideal.map_span, P.ideal_matrix_eq, Ideal.map_top]
  wronskian a b := by
    simp only [derivation_base_change_apply]
    refine Submodule.span_le_restrictScalars A B _ (Submodule.span_mono ?_ (P.wronskian a b))
    rintro _ ⟨w, hw, e, rfl⟩
    exact ⟨w, cutoff_estimate_le_restrict_scalars (A := A) (B := B) y 2 hw, e, rfl⟩
  gradient c e := by
    simp only [derivation_base_change_apply]
    refine Submodule.span_le_restrictScalars A B _ (Submodule.span_mono ?_ (P.gradient c e))
    rintro _ ⟨w, hw, a, b, rfl⟩
    exact ⟨w, cutoff_estimate_le_restrict_scalars (A := A) (B := B) y 2 hw, a, b, rfl⟩

private theorem chart_inclusion_at_generating_point (P : GeneratingPointData A ν g y) {c : ι}
    (hP : P.is_admissible_coordinate c) : (base_change_generating_points (B := B) M P).is_admissible_coordinate c := by
  intro m u v huv
  obtain ⟨s, hs, h⟩ := exists_common_chart_denominator (B := B) M y c
    (f := Sum.elim (fun i => (u i : K)) fun i => (v i : K)) (by rintro (i | i) <;> simp)
  set σ := algebraMap A K s with hσ
  let u' : Fin m → exists_chart_for_parameter_fiber A y c := fun i => ⟨σ * u i, h (.inl i)⟩
  let v' : Fin m → exists_chart_for_parameter_fiber A y c := fun i => ⟨σ * v i, h (.inr i)⟩
  have h0 := hP m u' v' fun j => by
    have hj := huv j
    simp only [base_change_generating_points, derivation_base_change_apply] at hj
    simp only [u', v', Derivation.leibniz, hσ, Derivation.map_algebraMap, smul_eq_mul,
      mul_zero, add_zero]
    rw [← hσ]
    calc ∑ i, σ * (u i : K) * (σ * P.deriv j (v i))
        = σ * σ * ∑ i, (u i : K) * P.deriv j (v i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hj, mul_zero]
  let _ : Algebra (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) := (chart_inclusion y c).toAlgebra
  have : IsScalarTower A (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext rfl
  have : SMulCommClass B (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) :=
    ⟨fun b a x => by simp only [Algebra.smul_def]; ring⟩
  have h1 := congrArg (KaehlerDifferential.map A B (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c)) h0
  simp only [map_sum, map_smul, KaehlerDifferential.map_D, map_zero] at h1
  set t : exists_chart_for_parameter_fiber B y c := algebraMap B (exists_chart_for_parameter_fiber B y c) (algebraMap A B s)
  have ht : IsUnit (t * t) :=
    have h := (IsLocalization.map_units B ⟨s, hs⟩).map (algebraMap B (exists_chart_for_parameter_fiber B y c))
    h.mul h
  have hcoe (x : exists_chart_for_parameter_fiber A y c) : (algebraMap (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) x : K) = x := rfl
  have hu : ∀ i, algebraMap (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) (u' i) = t * u i := fun i =>
    Subtype.ext (by simp [t, u', σ, hcoe, ← IsScalarTower.algebraMap_apply])
  have wed_100 : ∀ i, algebraMap (exists_chart_for_parameter_fiber A y c) (exists_chart_for_parameter_fiber B y c) (v' i) = t * v i := fun i =>
    Subtype.ext (by simp [t, v', σ, hcoe, ← IsScalarTower.algebraMap_apply])
  rw [← ht.smul_left_cancel, smul_zero, ← h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← algebraMap_smul (exists_chart_for_parameter_fiber B y c) (u' i), hu, wed_100, Derivation.leibniz,
    Derivation.map_algebraMap, smul_zero, add_zero, smul_smul, smul_smul]
  congr 1
  ring

theorem ideal_submodule_condition_1 : admissible_coordinates_base_change := by
  intro A B K ι ν _ _ _ _ _ _ _ M _ g y P
  exact ⟨base_change_generating_points M P, fun _ _ => rfl, rfl, rfl, fun _ => rfl,
    fun _ => chart_inclusion_at_generating_point M P⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
