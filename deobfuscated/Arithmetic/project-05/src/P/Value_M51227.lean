import P.PrescribedLocalFactors_M90224
import P.GenusIndex_M44316

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ}

def quadratic_feature_vector (e : Bool) (x : Fin g → ℂ) : genus_indexed_polynomial_family g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def theta_summand_1 (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g →
    ℂ) (b : period_coordinate_space (Fin g))
    (t : genus_indexed_polynomial_family g) : ℂ :=
  ∑' l, quadratic_feature_vector e (exists_uniform_model_threshold b l) t * (complex_phase (2 * (exists_uniform_model_threshold b l ⬝ᵥ z)) * term Ω b l)

def derivation_finset_family_compatibility (c : ℂ) (B : Matrix (genus_indexed_polynomial_family g) (genus_indexed_polynomial_family g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧
    Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure TwoSidedPhaseData (g M : ℕ) where
  left : paired_residue_indices (Fin g) M → paired_residue_indices (Fin g) M
  right : paired_residue_indices (Fin g) M → paired_residue_indices (Fin g) M
  phase : theta_coordinate_index g M → ℂ
  left_surjective : Function.Surjective left
  right_surjective : Function.Surjective right
  phase_pow_eq_one : ∀ r, phase r ^ (4 * M ^ 2) = 1
  perturbed_intersection_bound : ∀ χ, relation_map_condition χ → relation_map_condition (left ∘ χ)

namespace TwoSidedPhaseData

variable (s : TwoSidedPhaseData g M)

noncomputable def exists_complementary_rank_minor (P : genus_index_1 g) (r : theta_coordinate_index g M) : genus_indexed_polynomial_family g → ℂ :=
  s.phase r • theta_value_derivative_vector M P (r.map s.left s.right)

def genus_pair_relation (c d : ℂ) (P Q : genus_index_1 g) : Prop := ∃ B, derivation_finset_family_compatibility c B ∧
  ∀ r, theta_value_derivative_vector M P r = (if r.isRight then d else c) • s.exists_complementary_rank_minor Q r ᵥ* B

def PrescribedLocalFactors (P Q : genus_index_1 g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.genus_pair_relation c d P Q

def torsion_phase_transformation : Prop :=
  (∀ P, is_period_matrix P.1 → ∃ Q, is_period_matrix Q.1 ∧ s.PrescribedLocalFactors P Q) ∧ ∀ Q, is_period_matrix Q.1 →
    ∃ P, is_period_matrix P.1 ∧ s.PrescribedLocalFactors P Q

end TwoSidedPhaseData

noncomputable def matrix_form_value (P : genus_index_1 g) (x : Fin g → ℝ) : ℝ :=
  period_quadratic_value P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure ReducedThetaPoint (M : ℕ) (P : genus_index_1 g) : Prop where
  reduced : Med_100 P.1
  abs_re_le_half : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ matrix_form_value P fun i => l i / M

structure ThetaQuadraticLowerBound (M R : ℕ) (P : genus_index_1 g) : Prop where
  reciprocal_radius_condition : matrix_tolerance_condition (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ matrix_form_value P fun i => l i / M

noncomputable def symmetric_coordinate_matrix (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : genus_index_1 g :=
  (exists_pos_period_on M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def symmetric_exponent_vector (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ}

theorem symmetric_coordinates_add_smul (ξ v : Sym2 (Fin g) ⊕ Fin g → ℂ) (t : ℂ) :
    symmetric_coordinate_matrix M (ξ + t • v) = symmetric_coordinate_matrix M ξ + t • symmetric_coordinate_matrix M v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change exists_pos_period_on M (ξ ∘ .inl + t • v ∘ .inl) + _ = _
    rw [period_map_affine]
    ext i j
    simp only [symmetric_coordinate_matrix, Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [symmetric_coordinate_matrix, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem symmetric_coordinate_matrix_is_symmetric (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : (symmetric_coordinate_matrix M ξ).1.IsSymm := by
  exact (period_matrix_is_symm _).add (isSymm_diagonal _)

private noncomputable def symmetric_coordinate_map (g M : ℕ) :
    (Sym2 (Fin g) ⊕ Fin g → ℂ) →ₗ[ℂ] genus_index_1 g where
  toFun := symmetric_coordinate_matrix M
  map_add' ξ v := by simpa using symmetric_coordinates_add_smul ξ v 1
  map_smul' t v := by
    have h0 : symmetric_coordinate_matrix M (0 : Sym2 (Fin g) ⊕ Fin g → ℂ) = 0 := by
      ext <;> simp [symmetric_coordinate_matrix, exists_pos_period_on]
    simpa [h0] using symmetric_coordinates_add_smul (M := M) 0 v t

private theorem period_quadratic_positive :
    is_period_matrix (symmetric_coordinate_matrix M ξ).1 ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < period_quadratic_value (symmetric_coordinate_matrix M ξ).1 x := by
  refine ⟨fun h x hx => by
    simpa [period_quadratic_value] using h.2.dotProduct_mulVec_pos hx, fun h => ⟨symmetric_coordinate_matrix_is_symmetric ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa [period_quadratic_value] using h x hx
  exact isHermitian_iff_isSymm.2 ((symmetric_coordinate_matrix_is_symmetric ξ).map _)

private theorem quadratic_value_shift (t : ℂ) (x : Fin g → ℝ) :
    period_quadratic_value (symmetric_coordinate_matrix M fun j => ξ j + t).1 x = period_quadratic_value (symmetric_coordinate_matrix M ξ).1 x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x))) := by
  have e : (symmetric_coordinate_matrix M fun j => ξ j + t).1.map Complex.im = (symmetric_coordinate_matrix M ξ).1.map Complex.im
    +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 3) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [symmetric_coordinate_matrix, exists_pos_period_on, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply,
      diagonal_apply, Function.comp_apply, smul_eq_mul, hM, Complex.add_im, Complex.im_ofReal_mul,
      Finset.sum_add_distrib]
    split_ifs
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [period_quadratic_value, period_quadratic_value, e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add,
    dotProduct_smul, dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

private theorem matrix_form_translate (t : ℂ) (x : Fin g → ℝ) :
    matrix_form_value (symmetric_coordinate_matrix M fun j => ξ j + t) x = matrix_form_value (symmetric_coordinate_matrix M ξ) x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i)) := by
  have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [matrix_form_value, matrix_form_value, quadratic_value_shift]
  simp only [symmetric_coordinate_matrix, hM, Complex.im_ofReal_mul, Complex.add_im, mul_add,
    Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem eq_zero_of_symmetric_matrix_eq_zero (hM : M ≠ 0) (h : symmetric_coordinate_matrix M ξ = 0) : ξ = 0 := by
  have h2 : ∀ i, ξ (.inr i) = 0 :=
    fun i => by simpa [symmetric_coordinate_matrix, hM] using congrFun (congrArg Prod.snd h) i
  have h1 : exists_pos_period_on M (ξ ∘ .inl) = 0 := by simpa [symmetric_coordinate_matrix, h2] using congrArg Prod.fst h
  funext j
  rcases j with j | i
  · exact congrFun (eq_zero_of_period_zero hM h1) j
  · exact h2 i

theorem exists_symmetric_coordinates (hM : M ≠ 0) {P : genus_index_1 g} (h : P.1.IsSymm) :
    ∃ ξ, symmetric_coordinate_matrix M ξ = P := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  obtain ⟨η, hη⟩ := exists_period_of_symmetric hM (h.sub (isSymm_diagonal P.2))
  refine ⟨Sum.elim η fun i => P.2 i / M ^ 2, ?_⟩
  simp only [symmetric_coordinate_matrix, Sum.elim_comp_inl, Sum.elim_inr, mul_div_cancel₀ _ hM', hη,
    sub_add_cancel]

theorem is_open_symmetric_matrix_domain :
    IsOpen {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | is_period_matrix (symmetric_coordinate_matrix M ξ).1} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
    period_quadratic_value (symmetric_coordinate_matrix M z.1).1 z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
      (symmetric_coordinate_matrix M z.1).1 :=
      ((symmetric_coordinate_map g M).continuous_of_finiteDimensional.comp continuous_fst).fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < period_quadratic_value (symmetric_coordinate_matrix M η).1 x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (period_quadratic_positive.1 h x (by
        rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine period_quadratic_positive.2 fun x hx => ?_
  have tendsto_inv_pow_at_top_zero : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [period_quadratic_value, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left tendsto_inv_pow_at_top_zero).1 ((mul_pos_iff_of_pos_left tendsto_inv_pow_at_top_zero).1 h3)

theorem is_preconnected_symmetric_matrix_domain :
    IsPreconnected {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | is_period_matrix (symmetric_coordinate_matrix M ξ).1} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => period_quadratic_positive.2 fun x hx => ?_
  have e : (symmetric_coordinate_matrix M (a • ξ + b • η)).1.map Complex.im =
      a • (symmetric_coordinate_matrix M ξ).1.map Complex.im + b • (symmetric_coordinate_matrix M η).1.map Complex.im := by
    have e1 : symmetric_coordinate_matrix M (a • ξ + b • η) = (a : ℂ) • symmetric_coordinate_matrix M ξ +
      (b : ℂ) • symmetric_coordinate_matrix M η := by
      have := (symmetric_coordinate_map g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [period_quadratic_value, e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (period_quadratic_positive.1 hξ x hx) (period_quadratic_positive.1 hη x hx) ha hb
    hab

theorem is_compact_preimage_symmetric_matrix (hM : M ≠ 0) {K : Set (genus_index_1 g)} (hK : IsCompact K) :
    IsCompact {ξ | symmetric_coordinate_matrix M ξ ∈ K} := by
  exact ((symmetric_coordinate_map g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => eq_zero_of_symmetric_matrix_eq_zero hM h)).isCompact_preimage hK

theorem symmetric_matrix_domain_add (h : is_period_matrix (symmetric_coordinate_matrix M ξ).1) {t : ℂ} (ht : 0 ≤ t.im) :
    is_period_matrix (symmetric_coordinate_matrix M fun j => ξ j + t).1 := by
  refine period_quadratic_positive.2 fun x hx => ?_
  rw [quadratic_value_shift]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (period_quadratic_positive.1 h x hx) (by positivity)

theorem ThetaQuadraticLowerBound.exists_combined_theta_data {R : ℕ} (hR : R ≠ 0) (h : ThetaQuadraticLowerBound M R (symmetric_coordinate_matrix M ξ)) :
    is_period_matrix (symmetric_coordinate_matrix M ξ).1 := by
  have hR' : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
  refine period_quadratic_positive.2 fun x hx => lt_of_lt_of_le (mul_pos hR' ?_) (h.reciprocal_radius_condition x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem ThetaQuadraticLowerBound.exists_auxiliary_constant {R : ℕ} (hR : R ≠ 0) {P : genus_index_1 g} (h : ThetaQuadraticLowerBound M R P) :
    ThetaQuadraticLowerBound M (2 * R) P := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  refine ⟨fun x => le_trans ?_ (h.reciprocal_radius_condition x), fun l => le_trans ?_ (h.le l)⟩
  · have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    push_cast
    gcongr
    linarith
  · push_cast
    gcongr <;> linarith

theorem ThetaQuadraticLowerBound.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (4 * g + 8) * R ≤ B)
    (h : ThetaQuadraticLowerBound M R (symmetric_coordinate_matrix M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : ThetaQuadraticLowerBound M (2 * R) (symmetric_coordinate_matrix M fun j => ξ j + t) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hR)
  have hR' : (0 : ℝ) < R := one_pos.trans_le hR1
  have h3 : (M : ℝ) ^ 2 / B ≤ 1 / ((4 * g + 8) * R) := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp only [Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hB
  have h4 : ∀ {s q c : ℝ}, 0 ≤ s → 0 ≤ c → q ≤ (2 * g + 4) * (s + c) →
      -((s + c) / (2 * R)) ≤ t.im * (M ^ 2 * q) := fun {s q c} hs hc hq => by
    have h5 : (M : ℝ) ^ 2 / B * q ≤ (s + c) / (2 * R) :=
      calc _ ≤ (M : ℝ) ^ 2 / B * ((2 * g + 4) * (s + c)) := by gcongr
        _ ≤ 1 / ((4 * g + 8) * R) * ((2 * g + 4) * (s + c)) := by gcongr
        _ = _ := by
          field_simp
          ring
    rw [ht]
    calc _ ≤ -((M : ℝ) ^ 2 / B * q) := neg_le_neg h5
      _ = _ := by ring
  have h1 : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ x :=
    fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ x : Fin g → ℝ, (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := fun x => by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have h_loc_2946 : ∀ s : ℝ, s / R = s / (2 * R) + s / (2 * R) := fun s => by
    field_simp
    ring
  refine ⟨fun x => ?_, fun l => ?_⟩
  · have abv_100 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x)) (h1 x) le_rfl (by
      linarith [h1 x, h2 x])
    have h7 : 1 / (R : ℝ) * (x ⬝ᵥ x) ≤ period_quadratic_value (symmetric_coordinate_matrix M ξ).1 x := h.reciprocal_radius_condition x
    change _ ≤ period_quadratic_value _ x
    rw [quadratic_value_shift]
    rw [one_div_mul_eq_div, h_loc_2946] at h7
    rw [add_zero] at abv_100
    rw [one_div_mul_eq_div]
    push_cast
    linarith
  · have h7 := h.le l
    generalize hx : (fun i => (l i : ℝ) / M) = x at h7 ⊢
    have e : ∑ i, ((l i : ℝ) / M) ^ 2 = x ⬝ᵥ x := by simp [← hx, dotProduct, sq]
    have h_loc_9582 : 2 * ∑ i, x i ≤ x ⬝ᵥ x + g := by
      have : ∑ i, 2 * x i ≤ ∑ i, (x i * x i + 1) := Finset.sum_le_sum fun i _ => by
        nlinarith [sq_nonneg (x i - 1)]
      simpa [← Finset.mul_sum, Finset.sum_add_distrib, dotProduct] using this
    have abv_100 := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i) (h1 x) zero_le_one
      (by linarith [h2 x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have h_loc_102 : 1 / (2 * (R : ℝ)) ≤ R := (div_le_one (by positivity)).2 (by linarith) |>.trans hR1
    rw [e, h_loc_2946] at h7
    rw [add_div] at abv_100
    rw [e, matrix_form_translate]
    push_cast
    linarith

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g} {s : TwoSidedPhaseData g M}
    {c d : ℂ}

private theorem det_augmented_matrix (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem TwoSidedPhaseData.genus_pair_relation.value_1 (h : s.genus_pair_relation c d P Q) (r : theta_coordinate_index g M)
    (e : Bool) :
    theta_value_derivative_vector M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.exists_complementary_rank_minor Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem TwoSidedPhaseData.genus_pair_relation.exists_nearby_value_with_bounded_finset (h : s.genus_pair_relation c d P Q) (f : Option (Fin g) →
    paired_residue_indices (Fin g) M) :
    theta_frame_value M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) =>
        s.exists_complementary_rank_minor Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) =>
    theta_value_derivative_vector M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.exists_complementary_rank_minor Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.exists_complementary_rank_minor Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [TwoSidedPhaseData.exists_complementary_rank_minor, theta_value_derivative_vector]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply,
      Fintype.sum_option, zero]
  rw [theta_frame_value, e, det_smul, det_mul, det_augmented_matrix, mul_pow, mul_pow, hA,
    Fintype.card_option, Fintype.card_fin]
  ring

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex w_arith.AbelianHeights_1

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : genus_index_1 g}

private theorem period_quadratic_add (h : Ω.IsSymm) (v x : Fin g → ℝ) :
    period_quadratic_value Ω (v + x) = period_quadratic_value Ω v + 2 * ∑ j, x j * (Ω.map im *ᵥ v) j + period_quadratic_value Ω x := by
  have hs : v ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [period_quadratic_value, mulVec_add, add_dotProduct, dotProduct_add, hs]
  rw [two_mul, dotProduct.eq_1 x (Ω.map im *ᵥ v)]
  ring

private theorem Med_100.imaginary_mul_vec_le (h : Med_100 Ω) {v : Fin g → ℝ} {r : ℝ} (wed_100 : ∀ i,
    |v i| ≤ r) (j : Fin g) :
    |(Ω.map im *ᵥ v) j| ≤ g ^ 2 * r * (Ω j j).im := by
  rw [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (g * (Ω j j).im * r) fun i _ => ?_).trans_eq ?_)
  · have h₁ : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [abs_mul, map_apply, ← h.symm.apply j i]
    exact mul_le_mul h₁ (wed_100 i) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem exists_power_gap {L : ℝ} (hL : 1 ≤ L) (u : Fin g → ℝ) :
    ∃ k ≤ g, ∀ i, L ^ k < u i → L ^ (k + 1) < u i := by
  by_contra! n
  choose f h₁ h₂ using fun k : Fin (g + 1) => n k (Nat.lt_succ_iff.1 k.2)
  have key (k k' : Fin (g + 1)) (e : f k = f k') : k ≤ k' := not_lt.1 fun l =>
    ((h₁ k).trans_le (e ▸ h₂ k')).not_ge (pow_le_pow_right₀ hL l)
  simpa using Fintype.card_le_of_injective f fun k k' e =>
    le_antisymm (key k k' e) (key k' k e.symm)

theorem period_quadratic_lattice_bound (g : ℕ) : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Med_100 Ω → ∀ u : Fin g → ℝ,
    ∃ n : Fin g → ℤ,
    (∀ i, |u i - n i| ≤ (4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ∧
      (period_quadratic_value Ω fun i => u i - n i) + (∑ i,
        (n i : ℝ) ^ 2) / (4 * (g + 1).factorial) ≤ period_quadratic_value Ω u := by
  let K : ℝ := (g + 1).factorial
  have K₀ : 0 < K := Nat.cast_pos.2 (g + 1).factorial_pos
  have L₁ : 1 ≤ 4 * K * g ^ 2 + 1 := le_add_of_nonneg_left (by positivity)
  intro Ω h u
  obtain ⟨k, hk, hu⟩ := exists_power_gap L₁ fun i => |u i|
  have r₁ := one_le_pow₀ (n := k) L₁
  have r₂ := pow_le_pow_right₀ L₁ hk
  simp only [pow_succ _ k] at hu
  generalize (4 * K * g ^ 2 + 1) ^ k = r at hu r₁ r₂
  let n : Fin g → ℤ := fun i => if r < |u i| then ⌊u i⌋ else 0
  have hn (i) : |u i - n i| ≤ r ∧ 4 * K * g ^ 2 * r * |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := by
    simp only [n]
    split_ifs with c
    · have e : |u i - ⌊u i⌋| ≤ 1 := Int.abs_fract.trans_le (Int.fract_lt_one _).le
      have e' := (abs_sub_abs_le_abs_sub _ _).trans e
      refine ⟨e.trans r₁, ?_⟩
      rw [← sq_abs (⌊u i⌋ : ℝ), sq |_|]
      exact mul_le_mul_of_nonneg_right (by linarith [hu i c]) (abs_nonneg _)
    · simpa using c
  refine ⟨n, fun i => (hn i).1.trans r₂, ?_⟩
  have e := period_quadratic_add h.symm (fun i => u i - n i) fun i => n i
  rw [show ((fun i => u i - n i) + fun i => (n i : ℝ)) = u from funext fun i =>
    sub_add_cancel _ _] at e
  have form : ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ K * period_quadratic_value Ω fun i => n i := h.hermite.form _
  have mat_110 : ∑ i, (n i : ℝ) ^ 2 ≤ 2 * ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h.half_add_le_of_le i, sq_nonneg (n i : ℝ)]
  have cross : -∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ 4 * K * ∑ j, n j * (Ω.map im *ᵥ fun i =>
    u i - n i) j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := mul_le_mul_of_nonneg_left (h.imaginary_mul_vec_le (fun i => (hn i).1) j)
      (abs_nonneg (n j : ℝ))
    have b := mul_le_mul_of_nonneg_left (hn j).2 (le_trans (by norm_num) (h.half_add_le_of_le j))
    rw [← abs_mul] at a
    have c := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a) (show 0 ≤ 4 * K by positivity)
    linarith
  rw [e, add_assoc, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  change _ ≤ _ * (4 * K)
  linarith

theorem theta_quadratic_bound_of_reduced (g : ℕ) : period_matrix_size_bound g ≠ 0 ∧
    ∀ M ≠ 0, ∀ P : genus_index_1 g, ReducedThetaPoint M P → ThetaQuadraticLowerBound M (period_matrix_size_bound g) P := by
  have hρ := period_quadratic_lattice_bound g
  have hR : 8 * ((g + 1).factorial : ℝ) + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2 ≤
    period_matrix_size_bound g := by
    exact_mod_cast le_rfl
  generalize ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g : ℝ) = ρ at hρ hR
  generalize period_matrix_size_bound g = R at hR ⊢
  let K : ℝ := (g + 1).factorial
  have K₁ : 1 ≤ K := Nat.one_le_cast.2 (g + 1).factorial_pos
  change 8 * K + _ ≤ _ at hR
  have ρ₀ : 0 ≤ 8 * g * ρ ^ 2 := by positivity
  have R₀ : (0 : ℝ) < R := by linarith
  refine ⟨(Nat.cast_pos.1 R₀).ne', fun M hM P h => ⟨fun x => ?_, fun l => ?_⟩⟩
  · have a := h.reduced.exists_field_extension_of_integral x
    have b : 0 ≤ period_quadratic_value P.1 x := h.reduced.exi_130.2.posSemidef.dotProduct_mulVec_nonneg x
    push_cast at a
    rw [one_div, inv_mul_le_iff₀ R₀, dotProduct]
    simp only [← sq]
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith) b)
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 h.reduced.exi_130.2.isUnit fun i => (P.2 i).im
  have form (x) : matrix_form_value P x = period_quadratic_value P.1 (a + x) - period_quadratic_value P.1 a := by
    rw [period_quadratic_add h.reduced.symm, ha, matrix_form_value]
    ring
  have field_tower_derivation_property_of_uniformity (l : Fin g → ℤ) : ∃ n : Fin g → ℤ, (∀ i, |a i + l i / M - n i| ≤ ρ) ∧
      (∑ i, (n i : ℝ) ^ 2) / (4 * K) ≤ matrix_form_value P fun i => l i / M := by
    obtain ⟨n, h₁, h₂⟩ := hρ P.1 h.reduced (a + fun i => (l i : ℝ) / M)
    have h₃ := h.nonneg fun i => l i - M * n i
    rw [form, show (a + fun i => ((l i - M * n i : ℤ) : ℝ) / M) = fun i =>
      (a + fun i => (l i : ℝ) / M) i - n i by
      funext i
      simp only [Pi.add_apply]
      push_cast
      field_simp
      ring] at h₃
    exact ⟨n, h₁, by rw [form]; linarith⟩
  have small (i) : |a i| ≤ ρ := by
    obtain ⟨n, h₁, h₂⟩ := field_tower_derivation_property_of_uniformity 0
    have z : (n i : ℝ) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (by
        simpa [matrix_form_value, period_quadratic_value, dotProduct, div_le_iff₀ (show 0 < 4 * K by positivity)] using h₂)
    simpa [eq_zero_of_pow_eq_zero (le_antisymm z (sq_nonneg _))] using h₁ i
  obtain ⟨n, h₁, h₂⟩ := field_tower_derivation_property_of_uniformity l
  have sum : ∑ i, ((l i : ℝ) / M) ^ 2 ≤ 2 * ∑ i, (n i : ℝ) ^ 2 + 8 * g * ρ ^ 2 := by
    calc _ ≤ ∑ i, (2 * (n i : ℝ) ^ 2 + 8 * ρ ^ 2) := Finset.sum_le_sum fun i _ => by
          have u := abs_le.1 (h₁ i)
          have v := abs_le.1 (small i)
          have w : ((l i : ℝ) / M - n i) ^ 2 ≤ (2 * ρ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          nlinarith [sq_nonneg ((l i : ℝ) / M - 2 * n i)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin,
            nsmul_eq_mul]
          ring
  refine le_trans ?_ h₂
  have n₀ : 0 ≤ (∑ i, (n i : ℝ) ^ 2) / (4 * K) := by positivity
  have n₁ := div_mul_cancel₀ (∑ i, (n i : ℝ) ^ 2) (show 4 * K ≠ 0 by positivity)
  rw [sub_le_iff_le_add, div_le_iff₀ R₀]
  generalize (∑ i, (n i : ℝ) ^ 2) / (4 * K) = q at n₀ n₁
  nlinarith [mul_le_mul_of_nonneg_left (show 8 * K ≤ R by linarith) n₀]

theorem exists_compact_reduced_theta_cover (hM : M ≠ 0) (r : ℝ) : ∃ K : Set (genus_index_1 g), IsCompact K ∧
    (∀ P ∈ K, is_period_matrix P.1) ∧ ∀ P, ReducedThetaPoint M P → period_matrix_bound P.1 ≤ r → P ∈ K := by
  refine ⟨_, (is_compact_bounded_period_matrices g r).prod (isCompact_closedBall (0 : Fin g → ℂ) (1 + |r|)),
    fun P hP => hP.1.1.exi_130, fun P h hr => ⟨⟨h.reduced, hr⟩, ?_⟩⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have key (ε : ℤ) : 0 ≤ ε * (P.1 i i).im * ε + 2 * (ε * (P.2 i).im) := by
    have e := h.nonneg (Pi.single i (ε * M))
    rw [show (fun j => ((Pi.single i (ε * M) : Fin g → ℤ) j : ℝ) / M) = Pi.single i (ε : ℝ) by
      funext j
      by_cases c : j = i <;> simp [c, M₀]] at e
    simpa [matrix_form_value, period_quadratic_value, Pi.single_apply] using e
  have h₁ := key 1
  have h₂ := key (-1)
  have h₃ : (P.1 i i).im ≤ r := (Finset.single_le_sum (f := fun i => (P.1 i i).im)
    (fun i _ => le_trans (by norm_num) (h.reduced.half_add_le_of_le i)) (Finset.mem_univ i)).trans hr
  have h₄ := h.reduced.half_add_le_of_le i
  have h₅ := le_abs_self r
  push_cast at h₁ h₂
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.abs_re_le_half i) (abs_le.2 ⟨by
    linarith, by linarith⟩))

end NumberFieldEmbeddings_1

end
