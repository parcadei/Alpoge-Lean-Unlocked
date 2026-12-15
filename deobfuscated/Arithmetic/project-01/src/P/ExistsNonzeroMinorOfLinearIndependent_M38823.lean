import P.SmoothHomogeneousPresentation_M33250
import P.LocalRingMulMem_M85116

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def derivation_polynomial_family {n : ℕ} (E : Fin n → Derivation k K K) : Fin (n + 1) → polynomial_data_5 k K :=
  Fin.cons (0, 1) fun j => (E j, 0)

theorem exists_nonzero_minor_of_linear_independent_2 {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
    ∃ α : Fin m → Fin N, row_100 B α ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin N) K := Matrix.of B
  have hrank : A.rank = m := by
    rw [LinearIndependent.rank_matrix (M := A) hB, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  obtain ⟨κ, a, ha, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, commuting_matrix_polynomial_relation, hrank]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hS : LinearIndependent K (Matrix.of fun i b => B i ((a ∘ e) b)).col :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hS)).ne_zero

theorem augmented_forms_determinant {n P : ℕ} (v : Module.Basis (Fin (n + 1)) K (polynomial_data_5 k K))
    (ω : Fin P → Module.Dual K (polynomial_data_5 k K)) (E : Fin n → Derivation k K K)
    (α : Fin (n + 1) → Fin P) :
    row_100 (augmented_derivation_rows (fun a => (ω a).comp (LinearMap.inl K _ _)) (fun a => ω a (0, 1)) E) α =
      (Matrix.of fun i m => v.repr (derivation_polynomial_family E i) m).det *
        (Matrix.of fun m c => ω (α c) (v m)).det := by
  rw [← Matrix.det_mul]
  unfold row_100
  congr 1
  ext i c
  simp only [Matrix.of_apply, Matrix.mul_apply]
  have h : ∀ w : polynomial_data_5 k K, ω (α c) w = ∑ m, v.repr w m * ω (α c) (v m) := by
    intro w
    conv_lhs => rw [← v.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [← h]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [augmented_derivation_rows, derivation_polynomial_family]
  · simp [augmented_derivation_rows, derivation_polynomial_family]

theorem repr_det_eq_successor_minor {n : ℕ} (v : Module.Basis (Fin (n + 1)) K (polynomial_data_5 k K))
    (wed_100 : v 0 = (0, 1)) (E : Fin n → Derivation k K K) :
    (Matrix.of fun i m => v.repr (derivation_polynomial_family E i) m).det =
      (Matrix.of fun j m => v.repr (E j, 0) m.succ).det := by
  have h0 : v.repr ((0, 1) : polynomial_data_5 k K) = Finsupp.single 0 1 := by
    rw [← wed_100, Module.Basis.repr_self]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h0, Matrix.submatrix, derivation_polynomial_family]

theorem logarithmic_jacobian_factorization {n : ℕ} (E : Fin n → Derivation k K K) (z ζ u μ : Fin n → K)
    (hE : ∀ j m, E j (z m) / ζ m = E j (u m) / u m * μ m) :
    (Matrix.of fun j m => E j (z m) / ζ m).det = dyadic_derivation_condition.complement_jacobian E u * ∏ m, μ m := by
  have : (Matrix.of fun j m => E j (z m) / ζ m) =
      (Matrix.of fun j m => E j (u m) / u m) * Matrix.diagonal μ := by
    ext j m
    simp [Matrix.mul_diagonal, hE]
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  rfl

theorem chart_mem_valuation_ring {Y : ProjectiveImageCriterion k K} {O : ValuationSubring K}
    (hO : ∀ a : k, algebraMap k K a ∈ O) {b : Fin (Y.M + 1)} (hb : ∀ i, Y.x i / Y.x b ∈ O)
    {w : K} (hw : w ∈ Y.exists_chart_for_parameter_fiber b) : w ∈ O := by
  unfold ProjectiveImageCriterion.exists_chart_for_parameter_fiber at hw
  induction hw using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hb i
  | algebraMap r => exact hO r
  | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy

theorem exists_maximal_center_with_unit_complement {Y : ProjectiveImageCriterion k K} {O : ValuationSubring K} {b : Fin (Y.M + 1)}
    (hch : ∀ w ∈ Y.exists_chart_for_parameter_fiber b, w ∈ O) :
    ∃ q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b), q.asIdeal.IsMaximal ∧
      ∀ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal → O.valuation (t : K) = 1 := by
  let f : Y.exists_chart_for_parameter_fiber b →+* O :=
    { toFun := fun t => ⟨t, hch t t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let p := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hp : p ≠ ⊤ := by
    intro h
    have h1 : (1 : Y.exists_chart_for_parameter_fiber b) ∈ p := h ▸ Submodule.mem_top
    rw [Ideal.mem_comap, map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨M, hM, h_loc_18412⟩ := Ideal.exists_le_maximal p hp
  refine ⟨⟨M, hM.isPrime⟩, hM, fun t ht => ?_⟩
  have htp : f t ∉ IsLocalRing.maximalIdeal O := fun h => ht (h_loc_18412 (Ideal.mem_comap.2 h))
  rw [ValuationSubring.valuation_lt_one_iff] at htp
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hch _ t.2)) (not_lt.mp htp)

theorem valuation_eq_one_of_inverse_mem {O : ValuationSubring K} {w : K} (hw : w ∈ O) (hw' : w⁻¹ ∈ O)
    (h0 : w ≠ 0) : O.valuation w = 1 := by
  let u : Oˣ :=
    ⟨⟨w, hw⟩, ⟨w⁻¹, hw'⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩
  exact O.valuation_unit u

theorem local_ring_mem_valuation_ring {Y : ProjectiveImageCriterion k K} {O : ValuationSubring K} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)} (hch : ∀ w ∈ Y.exists_chart_for_parameter_fiber b, w ∈ O)
    (hq : ∀ t : Y.exists_chart_for_parameter_fiber b, t ∉ q.asIdeal → O.valuation (t : K) = 1) {w : K}
    (hw : w ∈ Y.localRing_1 b q) : w ∈ O := by
  obtain ⟨s, hs, hlo_119⟩ := hw
  have hs1 := hq s hs
  have hs0 : (s : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [this]
  refine O.mul_mem _ _ (hch _ hlo_119) ?_
  rw [← O.valuation_le_one_iff, map_inv₀, hs1, inv_one]

theorem exists_local_unit_of_add_one {Y : ProjectiveImageCriterion k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)}
    {w : K} (hw : w ∈ Y.localRing_1 b q) : ∃ u : K, (u = w ∨ u = w + 1) ∧ u ≠ 0 ∧
      u ∈ Y.localRing_1 b q ∧ u⁻¹ ∈ Y.localRing_1 b q := by
  obtain ⟨s, hs, hlo_119⟩ := hw
  have key : ∀ (u : K) (t : Y.exists_chart_for_parameter_fiber b), (s : K) * u = t → t ∉ q.asIdeal →
      u ≠ 0 ∧ u ∈ Y.localRing_1 b q ∧ u⁻¹ ∈ Y.localRing_1 b q := by
    intro u t hu ht
    have exc_101 : (t : K) ≠ 0 := fun h => ht (by
      rw [show t = 0 from Subtype.ext h]
      exact q.asIdeal.zero_mem)
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hu
      exact exc_101 hu.symm
    refine ⟨hu0, ⟨s, hs, by rw [hu]; exact t.2⟩, ⟨t, ht, ?_⟩⟩
    rw [← hu, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    exact s.2
  let r : Y.exists_chart_for_parameter_fiber b := ⟨(s : K) * w, hlo_119⟩
  by_cases hr : r ∈ q.asIdeal
  · refine ⟨w + 1, Or.inr rfl, key (w + 1) (r + s) (by simp [r, mul_add]) ?_⟩
    intro h
    exact hs (by simpa using q.asIdeal.sub_mem h hr)
  · exact ⟨w, Or.inl rfl, key w r rfl hr⟩

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
