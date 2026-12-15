module
public import P.BoundedDegreeValues_M35595
import P.HeightMulLe_M99787
import P.PolynomialIdentityOfDegreeBounds_M89227
import P.LtPrimePowerWindow_M30915

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel
open Corollaries_1.Curves_1.NumberFieldEmbedding

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

set_option maxHeartbeats 1600000 in
private theorem integral_specialization_height_estimate {P : F[X][X]} {t y : K} {e g : ℕ} {H : ℝ} {ι : Type} [Fintype ι]
    {f : ι → K} (hM : IntegralProjectiveFamily P t y) (h_loc_542 : P.Monic) (h_le_6047 : DegreeLe_1 P g)
    (h_loc_14008 : height_1 P ≤ H) (hι : Fintype.card ι ≤ g)
    (hw : IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e))
    (hinf : ∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]),
      q.eval 0 ≠ 0 ∧
      aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j)
    (hf : ∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ SubmoduleLimitModel F t y g H (f i))
    (hlo_136 : ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
      x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i)
    (d : ℕ) :
    ∃ s : Finset K, s.card ≤ g * (d + (g * g + (g + 1) ^ 2) + 1) + g ∧
      (∀ b ∈ s, b ∈ bounded_degree_values F t d ∧
        SubmoduleLimitModel F t y (d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g)
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
            (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) +
              (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
                ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
                  (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) *
            (1 + H)) b) ∧
      ∀ x ∈ bounded_degree_values F t d, x ∈ Submodule.span F (s : Set K) := by
  classical
  set local_ideal_condition := g * g + (g + 1) ^ 2 with hDN
  set ScaleDominates := g * (d + local_ideal_condition + 1) + g with h_le_2509
  set C0 : ℝ := 4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) with analytic_geometry
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ht_nonneg_of_number_field _) h_loc_14008
  set n := P.natDegree with hn
  have form_nonneg_of_mem : 0 < n := hM.natDegree_pos
  have hng : n ≤ g := h_le_6047.1
  have h_loc_15097 : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0 := hM.root
  have h_le_6454 : (1 : ℝ) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) := one_le_pow₀ (by linarith)
  have h_loc_7352 : ((g : ℝ) + 2) ^ (g + 1) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) :=
    pow_le_pow_right₀ (by linarith) (by nlinarith)
  have h_le_3170 : 0 ≤ C0 := by positivity
  choose A B hB0 h_mem_1346 h_loc_8252 h_le_7142 h_arg_5631 hAB using fun i => (hf i).2
  choose Q R h_arg_2438 h_loc_5131 h_loc_23105 h_le_7396 using fun i => polynomial_identity_of_degree_bounds h_loc_542 h_le_6047 h_loc_14008 (h_mem_1346 i) (h_le_7142 i) hH hH
  set Int_101 : F[X] := ∏ i, B i with hBc
  have h_le_7215 : Int_101 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hB0 i
  obtain ⟨h_arg_5507, h_arg_12861⟩ := prod_degree_and_coeff_height_bound Finset.univ B hH h_loc_8252 h_arg_5631
  have h_le_8268 : Int_101.natDegree ≤ g * g := h_arg_5507.trans (Nat.mul_le_mul_right _ hι)
  have h_le_4074 : ∀ m, ht (Int_101.coeff m) ≤ C0 * (1 + H) := by
    intro m
    refine (h_arg_12861 m).trans ?_
    have : ((g : ℝ) + 2) ^ (Finset.univ.card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
      pow_le_pow_right₀ (by linarith) (by simpa using Nat.succ_le_succ hι)
    have h4 : (1 : ℝ) ≤ 4 * ((g : ℝ) + 2) ^ 2 := by
      have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
          mul_le_mul_of_nonneg_right (this.trans h_loc_7352) (by linarith)
      _ = 1 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) := by ring
      _ ≤ 4 * ((g : ℝ) + 2) ^ 2 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [analytic_geometry]; ring
  set tensor_parameter_relations : ι → F[X] := fun i => ∏ k ∈ Finset.univ.erase i, B k with h_loc_490
  have hsplit : ∀ i, Int_101 = B i * tensor_parameter_relations i := fun i =>
    (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)).symm
  set h_loc_7468 : ι → Fin n → F[X] := fun i j => tensor_parameter_relations i * (R i).coeff j with h_arg_9593
  have hBf : ∀ i, aeval t Int_101 * f i = ∑ j : Fin n, aeval t (h_loc_7468 i j) * y ^ (j : ℕ) := by
    intro i
    have hr : (A i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        (R i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [h_arg_2438 i, eval₂_add, eval₂_mul, h_loc_15097, zero_mul, zero_add]
    rw [hsplit i, map_mul, mul_comm (aeval t (B i)), mul_assoc, hAB i, hr,
      eval₂_eq_sum form_nonneg_of_mem (h_loc_5131 i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h_arg_9593, map_mul]
    ring
  have h_le_8308 : ∀ i j, (h_loc_7468 i j).natDegree ≤ local_ideal_condition := by
    intro i j
    obtain ⟨hd, -⟩ := prod_degree_and_coeff_height_bound (Finset.univ.erase i) B hH h_loc_8252 h_arg_5631
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    calc _ ≤ (tensor_parameter_relations i).natDegree + ((R i).coeff j).natDegree := natDegree_mul_le
      _ ≤ g * g + (g + 1) ^ 2 := add_le_add (hd.trans (Nat.mul_le_mul_right _ hc)) (h_loc_23105 i j)
  have h_le_388 : ∀ i j m, ht ((h_loc_7468 i j).coeff m) ≤ C0 * (1 + H) := by
    intro i j m
    obtain ⟨hd, hh⟩ := prod_degree_and_coeff_height_bound (Finset.univ.erase i) B hH h_loc_8252 h_arg_5631
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    have h_le_4744 : ∀ k, ht ((tensor_parameter_relations i).coeff k) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H) := by
      intro k
      refine (hh k).trans ?_
      have : ((g : ℝ) + 2) ^ ((Finset.univ.erase i).card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
            mul_le_mul_of_nonneg_right (this.trans h_loc_7352) (by linarith)
        _ = _ := by ring
    have h1 := coeff_mul_height_le (D := g * g) (hd.trans (Nat.mul_le_mul_right _ hc)) h_le_4744
      (fun k => h_le_7396 i j k) (by positivity) m
    refine h1.trans ?_
    have hgg : ((g * g : ℕ) : ℝ) + 1 ≤ ((g : ℝ) + 2) ^ 2 := by push_cast; nlinarith
    set Y := ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)
    have hS : Y * (1 + H) + Y * (1 + H + H) + 1 ≤ 4 * Y * (1 + H) := by nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ 2 * (4 * Y * (1 + H)) :=
          mul_le_mul hgg hS (by positivity) (by positivity)
      _ = _ := by rw [analytic_geometry]; ring
  set bounded_transcendence_basis_and_generators := d + local_ideal_condition with h_loc_21159
  let E : ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → K := Sum.elim (fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ)) f
  let orbit_approximation : (((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → F) → Fin n → F[X] := fun v j =>
    (∑ p : Fin n × Fin (bounded_transcendence_basis_and_generators + 1),
      if p.1 = j then C (v (Sum.inl p)) * (Int_101 * X ^ (p.2 : ℕ)) else 0) +
      ∑ i, C (v (Sum.inr i)) * h_loc_7468 i j
  let entry : Fin n → ℕ → ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → F := fun j m => Sum.elim
    (fun p => if p.1 = j then (Int_101 * X ^ (p.2 : ℕ)).coeff m else 0) (fun i => (h_loc_7468 i j).coeff m)
  have hcoeff : ∀ v j m, (orbit_approximation v j).coeff m = ∑ c, entry j m c * v c := by
    intro v j m
    simp only [orbit_approximation, entry, coeff_add, finsetSum_coeff, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · split_ifs
      · rw [coeff_C_mul, mul_comm]
      · simp
    · rw [coeff_C_mul, mul_comm]
  have h_loc_2004 : ∀ i, aeval t Int_101 * f i = ∑ j : Fin n, aeval t (h_loc_7468 i j) * y ^ (j : ℕ) := hBf
  have hident : ∀ v : ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → F, aeval t Int_101 * ∑ c, v c • E c =
      ∑ j : Fin n, aeval t (orbit_approximation v j) * y ^ (j : ℕ) := by
    intro v
    have h1 : ∑ j : Fin n, ∑ p : Fin n × Fin (bounded_transcendence_basis_and_generators + 1),
        aeval t (if p.1 = j then C (v (Sum.inl p)) * (Int_101 * X ^ (p.2 : ℕ)) else 0) * y ^ (j : ℕ) =
        ∑ p : Fin n × Fin (bounded_transcendence_basis_and_generators + 1), aeval t Int_101 * (v (Sum.inl p) • E (Sum.inl p)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.1 (fun j _ hj => by
        rw [ite_eq_right (fun h => hj h.symm), map_zero,
        zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, E,
        Sum.elim_inl]
      ring
    have h2 : ∑ j : Fin n, ∑ i, aeval t (C (v (Sum.inr i)) * h_loc_7468 i j) * y ^ (j : ℕ) =
        ∑ i, aeval t Int_101 * (v (Sum.inr i) • E (Sum.inr i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [E, Sum.elim_inr]
      rw [Algebra.smul_def, mul_left_comm, h_loc_2004 i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, aeval_C]
      ring
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← h1, ← h2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [orbit_approximation, map_add, add_mul, map_sum, Finset.sum_mul]
  set h_loc_24963 := bounded_transcendence_basis_and_generators + g * g + local_ideal_condition + 1 with h_loc_1444
  have h_le_8216 : ∀ v j, (orbit_approximation v j).natDegree ≤ bounded_transcendence_basis_and_generators + g * g + local_ideal_condition := by
    intro v j
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
      split_ifs
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have h1 := p.2.isLt
        have h2 := natDegree_X_pow_le (R := F) (p.2 : ℕ)
        linarith
      · simp
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ((h_le_8308 i j).trans ?_)
      linarith
  have h_loc_576 : ∀ j m c, ht (entry j m c) ≤ C0 * (1 + H) := by
    intro j m c
    cases c with
    | inl p =>
      simp only [entry, Sum.elim_inl]
      split_ifs
      · rw [coeff_mul_X_pow']
        split_ifs
        · exact h_le_4074 _
        · rw [height_zero]; positivity
      · rw [height_zero]; positivity
    | inr i => exact h_le_388 i j m
  have exists_det_difference_representation : ∀ v : ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → F,
      Matrix.mulVec (fun (r : {r : Fin n × Fin h_loc_24963 //
        d + Int_101.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c => entry r.1.1 r.1.2 c) v = 0 ↔
      ∀ j : Fin n, ∀ m, d + Int_101.natDegree < m + e * (j : ℕ) → (orbit_approximation v j).coeff m = 0 := by
    intro v
    constructor
    · intro h j m hm
      by_cases hmM : m < h_loc_24963
      · have := congrFun h ⟨(j, ⟨m, hmM⟩), hm⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [hcoeff]
        exact this
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h_le_8216 v j) (by omega))
    · intro h
      funext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hcoeff]
      exact h _ _ r.2
  obtain ⟨w, hw0, h_loc_22753, h_arg_2882⟩ := exists_kernel_generators_height_le
    (fun (r : {r : Fin n × Fin h_loc_24963 // d + Int_101.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c =>
      entry r.1.1 r.1.2 c) (C0 * (1 + H)) (by positivity) (fun r c => h_loc_576 _ _ _)
  have h_loc_5470 : IsIntegral (Algebra.adjoin F {t}) t := by
    have : t = algebraMap (Algebra.adjoin F {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have h_loc_2761 := integral_over_shifted_adjoin hM h_loc_542
  have h_loc_15437 : ∀ v : ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → F,
      IsIntegral (Algebra.adjoin F {t}) (∑ c, v c • E c) := by
    intro v
    refine Subalgebra.sum_mem (integralClosure (Algebra.adjoin F {t}) K) fun c _ => ?_
    change IsIntegral _ _
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
    refine isIntegral_algebraMap.mul ?_
    cases c with
    | inl p => exact (h_loc_5470.pow _).mul (h_loc_2761.pow _)
    | inr i => exact (hf i).1
  have local_valuation_transfer_of_variable_family : ∀ v : ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → F, aeval t Int_101 * ∑ c, v c • E c =
      ∑ j ∈ Finset.range n, aeval t (if h : j < n then orbit_approximation v ⟨j, h⟩ else 0) * y ^ j := by
    intro v
    rw [hident, ← Fin.sum_univ_eq_sum_range
      (fun j => aeval t (if h : j < n then orbit_approximation v ⟨j, h⟩ else 0) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt]
  have hmem : ∀ v : ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → F,
      (∀ j : Fin n, ∀ m, d + Int_101.natDegree < m + e * (j : ℕ) → (orbit_approximation v j).coeff m = 0) →
      ∑ c, v c • E c ∈ bounded_degree_values F t d := by
    intro v wed_100
    refine ⟨h_loc_15437 v, (integral_inverse_iff_exists_coordinates hM e d hw hinf Int_101 h_le_7215 _ _ (h_loc_15437 v) (local_valuation_transfer_of_variable_family v)).mpr ?_⟩
    intro j hj m hm
    rw [dite_eq_left hj]
    exact wed_100 ⟨j, hj⟩ m hm
  have hcard : Fintype.card ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) ≤ ScaleDominates := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [h_le_2509]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hng) hι
  have h_le_802 : ∀ k j m, ht ((orbit_approximation (w k) j).coeff m) ≤
      (ScaleDominates : ℝ) * (C0 + ScaleDominates.factorial * (ScaleDominates * C0 + 1) + 1) * (1 + H) := by
    intro k j m
    rw [hcoeff]
    refine (ht_sum_le_sum_add_log_two _ _).trans ?_
    set N := Fintype.card ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι)
    have h_loc_5629 : ∀ c, ht (entry j m c * w k c) ≤
        C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1) :=
      fun c => (height_mul_le_2 _ _).trans (add_le_add (h_loc_576 j m c) (h_arg_2882 k c))
    calc _ ≤ ∑ c : ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι),
          (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) +
            ((Finset.univ : Finset ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι)).card : ℝ) :=
          add_le_add (Finset.sum_le_sum fun c _ => h_loc_5629 c) le_rfl
      _ = N * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := height_bound_of_scale_domination hcard h_le_3170 hH
  have h_le_6909 : 1 ≤ ScaleDominates := by rw [h_le_2509]; nlinarith
  refine ⟨Finset.univ.image (fun k => ∑ c, w k c • E c), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hcard)
  · intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
    have hk := (exists_det_difference_representation (w k)).mp (hw0 k)
    refine ⟨hmem _ hk, ?_⟩
    have h_loc_13737 : ∀ i, (∑ j : Fin n, C (orbit_approximation (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = 0 ∨
        ∃ j, (∑ j : Fin n, C (orbit_approximation (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = orbit_approximation (w k) j := by
      intro i
      simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hi : i < n
      · right
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm))
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      · left
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : i = (j : ℕ)) => hi (h ▸ j.isLt)
    have h_loc_15676 : C0 * (1 + H) ≤ (ScaleDominates : ℝ) * (C0 + ScaleDominates.factorial * (ScaleDominates * C0 + 1) + 1) * (1 + H) := by
      have h1 : (1 : ℝ) ≤ ScaleDominates := by exact_mod_cast h_le_6909
      have h2 : C0 ≤ (ScaleDominates : ℝ) * (C0 + ScaleDominates.factorial * (ScaleDominates * C0 + 1) + 1) := by
        have : C0 ≤ C0 + ScaleDominates.factorial * (ScaleDominates * C0 + 1) + 1 := by
          have : (0 : ℝ) ≤ ScaleDominates.factorial * (ScaleDominates * C0 + 1) := by positivity
          linarith
        nlinarith
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    refine ⟨∑ j : Fin n, C (orbit_approximation (w k) j) * (X : F[X][X]) ^ (j : ℕ), Int_101, h_le_7215, ⟨?_, fun i => ?_⟩,
      ?_, fun i m => ?_, fun m => (h_le_4074 m).trans h_loc_15676, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.isLt
      linarith
    · rcases h_loc_13737 i with h | ⟨j, h⟩
      · rw [h]; simp
      · rw [h]; refine (h_le_8216 _ _).trans ?_; linarith
    · linarith
    · rcases h_loc_13737 i with h | ⟨j, h⟩
      · rw [h, coeff_zero, height_zero]; positivity
      · rw [h]; exact h_le_802 k j m
    · rw [hident]
      simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
      rfl
  · intro x hx
    obtain ⟨exists_preimage_of_mem_degree_zero, c, hx0⟩ := hlo_136 x hx.1
    set local_pair_relation := exists_preimage_of_mem_degree_zero %ₘ P with hlo_118
    have h_le_1365 : ∀ j, n ≤ j → local_pair_relation.coeff j = 0 := by
      intro j hj
      apply coeff_eq_zero_of_degree_lt
      calc local_pair_relation.degree < P.degree := degree_modByMonic_lt _ h_loc_542
        _ = n := degree_eq_natDegree h_loc_542.ne_zero
        _ ≤ j := by exact_mod_cast hj
    have h_ne_zero_861 : exists_preimage_of_mem_degree_zero.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        local_pair_relation.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      conv_lhs => rw [← modByMonic_add_div exists_preimage_of_mem_degree_zero P]
      rw [eval₂_add, eval₂_mul, h_loc_15097, zero_mul, add_zero]
    let M' : Fin n → F[X] := fun j => Int_101 * local_pair_relation.coeff j + ∑ i, C (c i) * h_loc_7468 i j
    have h_loc_10487 : aeval t Int_101 * x = ∑ j : Fin n, aeval t (M' j) * y ^ (j : ℕ) := by
      have h2 : ∑ i, aeval t Int_101 * (algebraMap F K (c i) * f i) =
          ∑ j : Fin n, ∑ i, aeval t (C (c i) * h_loc_7468 i j) * y ^ (j : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, h_loc_2004 i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, aeval_C]
        ring
      rw [hx0, h_ne_zero_861, eval₂_eq_sum form_nonneg_of_mem h_le_1365, mul_add, Finset.mul_sum, Finset.mul_sum, h2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M', map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
      ring
    have h_loc_19113 : aeval t Int_101 * x = ∑ j ∈ Finset.range n,
        aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j := by
      rw [h_loc_10487, ← Fin.sum_univ_eq_sum_range
        (fun j => aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
    have h_exists_120 := (integral_inverse_iff_exists_coordinates hM e d hw hinf Int_101 h_le_7215 _ x hx.1 h_loc_19113).mp hx.2
    have h_loc_6558 : ∀ j : Fin n, ∀ m, d + Int_101.natDegree < m + e * (j : ℕ) → (M' j).coeff m = 0 := by
      intro j m hm
      have := h_exists_120 j j.isLt m hm
      rwa [dite_eq_left j.isLt] at this
    have h_loc_15226 : ∀ j : Fin n, (local_pair_relation.coeff j).natDegree < bounded_transcendence_basis_and_generators + 1 := by
      intro j
      have h_le_8374 : (M' j).natDegree ≤ d + Int_101.natDegree :=
        natDegree_le_iff_coeff_eq_zero.mpr fun m hm => h_loc_6558 j m (by
          have : d + Int_101.natDegree < m := by exact_mod_cast hm
          omega)
      have hS : (∑ i, C (c i) * h_loc_7468 i j).natDegree ≤ local_ideal_condition :=
        natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (h_le_8308 i j)
      by_cases h0 : local_pair_relation.coeff j = 0
      · rw [h0, natDegree_zero]; omega
      have heq : Int_101 * local_pair_relation.coeff j = M' j - ∑ i, C (c i) * h_loc_7468 i j := by
        simp only [M', add_sub_cancel_right]
      have h1 : (Int_101 * local_pair_relation.coeff j).natDegree = Int_101.natDegree + (local_pair_relation.coeff j).natDegree :=
        natDegree_mul h_le_7215 h0
      have h2 : (Int_101 * local_pair_relation.coeff j).natDegree ≤ d + Int_101.natDegree + local_ideal_condition := by
        rw [heq]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact h_le_8374.trans (Nat.le_add_right _ _)
        · exact hS.trans (Nat.le_add_left _ _)
      rw [h1] at h2
      linarith only [h2, h_loc_21159]
    obtain ⟨v, h_arg_12360⟩ : ∃ v : ((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → F,
        v = Sum.elim (fun p => (local_pair_relation.coeff p.1).coeff p.2) c := ⟨_, rfl⟩
    have hsum : ∀ a : F[X], a.natDegree < bounded_transcendence_basis_and_generators + 1 →
        ∑ k : Fin (bounded_transcendence_basis_and_generators + 1), C (a.coeff k) * X ^ (k : ℕ) = a := by
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun k => C (a.coeff k) * X ^ k)]
      conv_rhs => rw [as_sum_range' a (bounded_transcendence_basis_and_generators + 1) ha]
      simp only [C_mul_X_pow_eq_monomial]
    have h_loc_24619 : ∀ j, orbit_approximation v j = M' j := by
      intro j
      simp only [orbit_approximation, M', h_arg_12360, Sum.elim_inl, Sum.elim_inr]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j
        (fun b _ hb => Finset.sum_eq_zero fun k _ => ite_eq_right hb)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      conv_rhs => rw [← hsum (local_pair_relation.coeff j) (h_loc_15226 j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have h_loc_8019 := (exists_det_difference_representation v).mpr fun j m hm => by rw [h_loc_24619]; exact h_loc_6558 j m hm
    have h_mem_2204 := h_loc_22753 v h_loc_8019
    have h_loc_2569 : ∑ c', v c' • E c' = x := by
      rw [Fintype.sum_sum_type, hx0, h_ne_zero_861, eval₂_eq_sum form_nonneg_of_mem h_le_1365]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [aeval_eq_sum_range' (h_loc_15226 j), Finset.sum_mul,
          ← Fin.sum_univ_eq_sum_range (fun k => (local_pair_relation.coeff j).coeff k • t ^ k * y ^ (j : ℕ))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [h_arg_12360, E, Sum.elim_inl, smul_mul_assoc]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [h_arg_12360, E, Sum.elim_inr, Algebra.smul_def]
    let L : (((Fin n × Fin (bounded_transcendence_basis_and_generators + 1)) ⊕ ι) → F) →ₗ[F] K :=
      { toFun := fun u => ∑ c', u c' • E c'
        map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have := Submodule.apply_mem_span_image_of_mem_span L h_mem_2204
    rw [← h_loc_2569]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)

theorem intermediate_field_valuation_bound_16 : valuation_comparison_of_lift := by
  intro G G' hGG' F K _ _ _ _ P t y e g H ι _ f _ hM h_loc_542 h_le_6047 h_loc_14008 _ hι hw hinf hf hlo_136 d
  obtain ⟨s, hs, eval2_smul_of_is_homogeneous, commuting_matrix_polynomial_relation⟩ := integral_specialization_height_estimate hM h_loc_542 h_le_6047 h_loc_14008 hι hw hinf hf hlo_136 d
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ht_nonneg_of_number_field _) h_loc_14008
  have hg : 1 ≤ g := hM.natDegree_pos.trans_le h_le_6047.1
  obtain ⟨h1, h2, h3⟩ := exists_iterated_exponential_bound hGG'.1 (d := d) hg
  have intermediate_field_integrality_33 : G^[6] (g + d) ≤ G' (g + d) :=
    (iterate_mono_of_prime_power_window hGG'.1 (by norm_num : 6 ≤ 99) le_rfl).trans (hGG'.2 _)
  refine ⟨s, hs.trans (h1.trans intermediate_field_integrality_33), fun b hb => ⟨(eval2_smul_of_is_homogeneous b hb).1, submodule_limit_model_mono_1 (eval2_smul_of_is_homogeneous b hb).2
    (h2.trans intermediate_field_integrality_33) ?_⟩, commuting_matrix_polynomial_relation⟩
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have h_loc_24669 := h3.trans intermediate_field_integrality_33
  have : (((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
      (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) +
        (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
            (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) : ℕ) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast h_loc_24669
  refine le_trans (le_of_eq ?_) this
  push_cast
  ring

end Corollaries_1.Curves_1
