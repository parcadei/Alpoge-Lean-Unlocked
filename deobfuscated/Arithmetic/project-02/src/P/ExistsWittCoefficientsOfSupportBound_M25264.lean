import P.ExistsRightInverseMinorBound_M91915
import P.BoundOfDisjointPrimeSupports_M52825

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities

open Module IntermediateFieldIndependence_2 RingExpr IntegralZeroSetBounds Data_1 Matrix

variable {k : Type} [Field k] {M r : ℕ} (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) (Fin M) k) {ω : Fin M → ℝ}

theorem lattice_coordinate_eq_sum_mul (A' : Matrix (Fin r) (Fin M) k) (x : FiniteIndexStabilizerSubgroup r M) (j : Fin M) : siegel_lattice_integrality A A' x j = ∑ l, exists_spanning_families_of_power_bound A x l * A' l j := by
  rw [siegel_lattice_integrality, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem coordinate_size_eq_card_pow (x : FiniteIndexStabilizerSubgroup r M) : bounded_doubled_coordinates v A ω x = (isi_100 v A ω (exists_spanning_families_of_power_bound A x))⁻¹ := by simp only [bounded_doubled_coordinates, isi_100, lattice_coordinate_eq_sum_mul]

theorem abs_minor_det_le (a : Fin r → k) (j : Fin M) : v (∑ i, a i * A i j) * ω j ≤ isi_100 v A ω a :=
  le_ciSup (f := fun j => v (∑ i, a i * A i j) * ω j) (Set.finite_range _).bddAbove j

theorem local_simple_root_criterion (hω : ∀ j, ∃ c, c ≠ 0 ∧ ω j = v c) (x : FiniteIndexStabilizerSubgroup r M) :
    ∃ c, bounded_doubled_coordinates v A ω x = v c ∧ ∀ j, v (∑ i, (c • exists_spanning_families_of_power_bound A x) i * A i j) * ω j ≤ 1 := by
  have : Nonempty (Fin M) := ⟨x.1 x.2⟩
  obtain ⟨j₀, h⟩ := exists_eq_ciSup_of_finite (f := fun j => v (∑ i, exists_spanning_families_of_power_bound A x i * A i j) * ω j)
  obtain ⟨c, -, hc⟩ := hω j₀
  have e : bounded_doubled_coordinates v A ω x = v ((∑ i, exists_spanning_families_of_power_bound A x i * A i j₀) * c)⁻¹ := by
    rw [coordinate_size_eq_card_pow, isi_100, ← h, hc, map_inv₀, map_mul]
  refine ⟨_, e, fun j => ?_⟩
  have h0 : 0 ≤ (isi_100 v A ω (exists_spanning_families_of_power_bound A x))⁻¹ := by rw [← coordinate_size_eq_card_pow, e]; exact v.nonneg _
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, map_mul, ← e, coordinate_size_eq_card_pow, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (abs_minor_det_le v A _ j) h0).trans inv_mul_le_one

theorem exists_witt_coefficients_of_support_bound (transformed_chart_value : ObservableFiltrationHypotheses) (hω : ∀ j, 0 < ω j) (hA : LinearIndependent k A) : ∃ σ : Fin r → Fin M,
    (∀ i, 0 < bounded_doubled_coordinates v A ω (σ, i)) ∧ ∀ a : Fin r → k, ∃ c : Fin r → k, a = ∑ i, c i • exists_spanning_families_of_power_bound A (σ, i) ∧
      (isi_100 v A ω a ≤ 1 → ∀ i, v (c i) ≤ bounded_doubled_coordinates v A ω (σ, i)) := by
  obtain ⟨-, hle, -, hmax, hpos⟩ := (transformed_chart_value k _ r A).2 v ω fun j => (hω j).le
  have hpos := hpos hA hω
  obtain ⟨σ, hσ⟩ := hmax.resolve_right hpos.ne'
  have hD : 0 < v (A.submatrix id σ).det := pos_of_mul_pos_left (hσ ▸ hpos) (Finset.prod_pos fun j _ => hω _).le
  have hd : (A.submatrix id σ).det ≠ 0 := v.pos_iff.mp hD
  have hn (i : Fin r) : isi_100 v A ω (exists_spanning_families_of_power_bound A (σ, i)) = v (A.submatrix id σ).det * ω (σ i) := by
    refine le_antisymm (Real.iSup_le (fun j => ?_) (mul_pos hD (hω _)).le) ?_
    · have h1 := hle (Function.update σ i j)
      have h2 : ∏ p, ω (Function.update σ i j p) = ω j * ∏ p ∈ Finset.univ.erase i, ω (σ p) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)])
      rw [h2, hσ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc] at h1
      rw [← lattice_coordinate_eq_sum_mul, siegel_lattice_integrality, AbsoluteValueIndependence_1.update_col_submatrix]
      exact le_of_mul_le_mul_right h1 (Finset.prod_pos fun j _ => hω _)
    · have := abs_minor_det_le v A (ω := ω) (exists_spanning_families_of_power_bound A (σ, i)) (σ i)
      rwa [← lattice_coordinate_eq_sum_mul, siegel_lattice_integrality, AbsoluteValueIndependence_1.update_col_submatrix, Function.update_eq_self] at this
  refine ⟨σ, fun i => ?_, fun a => ⟨fun i => (∑ l, a l * A l (σ i)) / (A.submatrix id σ).det, ?_, fun ha i => ?_⟩⟩
  · rw [coordinate_size_eq_card_pow, hn]
    exact inv_pos.mpr (mul_pos hD (hω _))
  · have : (a ᵥ* A.submatrix id σ) ᵥ* (A.submatrix id σ).adjugate = (A.submatrix id σ).det • a := by
      rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
    funext l
    have := congrFun this l
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, submatrix_apply, id] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, exists_spanning_families_of_power_bound, div_mul_eq_mul_div, ← Finset.sum_div, this]
    field_simp
  · rw [coordinate_size_eq_card_pow, hn, map_div₀, div_le_iff₀ hD, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hD.ne', ← div_eq_mul_inv,
      le_div_iff₀ (hω _)]
    exact (abs_minor_det_le v A a (σ i)).trans ha

theorem derivation_matrix_factorization_1 {T : Type} [Fintype T] (c : Matrix (Fin r) T k) (x : Matrix T (Fin r) k) :
    (c * x).det = ∑ a : Fin r → T, (∏ i, c i (a i)) * (x.submatrix a id).det := by
  have h : c * x = fun i => ∑ t, c i t • x t := by
    ext i j
    simp [mul_apply]
  rw [h]
  refine (detRowAlternating.toMultilinearMap.map_sum (fun i t => c i t • x t)).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  exact detRowAlternating.toMultilinearMap.map_smul_univ (fun i => c i (a i)) fun i => x (a i)

theorem weighted_sum_valuation_bound (wed_100 : IsNonarchimedean v) (hω : ∀ j, 0 < ω j) {T : Type} [Fintype T] (c : Matrix (Fin r) T k)
    (x : Matrix T (Fin M) k) (u : T → ℝ) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hc : ∀ i a, v (c i a) ≤ t * u a)
    (h : ∀ a : Fin r → T, valuation_constant v (x.submatrix a id) ω * ∏ i, u (a i) ≤ B) : valuation_constant v (c * x) ω ≤ t ^ r * B := by
  refine Real.iSup_le (fun σ => ?_) (by positivity)
  have hW : 0 < ∏ j, ω (σ j) := Finset.prod_pos fun j _ => hω _
  rw [← le_div_iff₀ hW, show (c * x).submatrix id σ = c * x.submatrix id σ from rfl, derivation_matrix_factorization_1]
  refine AbsoluteValueIndependence_1.bound_of_disjoint_prime_supports wed_100 _ _ (by positivity) fun a _ => ?_
  have h1 : v (∏ i, c i (a i)) ≤ t ^ r * ∏ i, u (a i) := by
    rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hc i _
  have h2 : v ((x.submatrix a id).submatrix id σ).det * ∏ j, ω (σ j) ≤ valuation_constant v (x.submatrix a id) ω :=
    le_ciSup (f := fun σ : Fin r → Fin M => v ((x.submatrix a id).submatrix id σ).det * ∏ j, ω (σ j))
      (Set.finite_range _).bddAbove σ
  rw [le_div_iff₀ hW, map_mul, mul_assoc]
  refine (mul_le_mul h1 h2 (mul_nonneg (v.nonneg _) hW.le) ((v.nonneg _).trans h1)).trans ?_
  rw [mul_assoc, mul_comm (∏ i, u (a i))]
  exact mul_le_mul_of_nonneg_left (h a) (by positivity)

end w_arith.ValuedFieldExtensions_5.wit_100.SignedPairingIdentities
