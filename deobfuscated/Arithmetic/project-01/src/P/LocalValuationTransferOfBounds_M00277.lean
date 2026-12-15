import P.ExistsPrimeLeOfDerivativeDetNotMem_M31542
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial Module Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open ValuedFieldExtensions_6 (affineHeight_1 translated_modular_norm sup_coordinate_valuation Over)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition polynomial_system_over_subfield exists_ball_eventually_regular)
noncomputable section
variable {ι τ : Type}

theorem exists_polynomial_over_subfield {k : Type} [Field k] {k₀ : Subfield k} {P : MvPolynomial τ k} (h : GeneratedFunctionAlgebra k₀ P) :
    ∃ P₀ : MvPolynomial τ k₀, map k₀.subtype P₀ = P :=
  ⟨∑ α ∈ P.support, monomial α ⟨_, h α⟩, by rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm⟩
theorem is_alg_closed_of_filtered_span {k : Type} [Field k] [IsAlgClosed k] {k₀ : Subfield k} (h : filtered_span_condition k₀) : IsAlgClosed k₀ :=
  .of_exists_root _ fun p m i => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero k p (Polynomial.degree_pos_of_irreducible i).ne'
    exact ⟨⟨x, h x ⟨p, m.ne_zero, hx⟩⟩, (algebraMap k₀ k).injective
      ((Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _).symm.trans (hx.trans (map_zero _).symm))⟩
theorem valuation_eval_homogeneous_le {R Ω : Type} [CommRing R] [Field Ω] (O : ValuationSubring Ω) (ρ : R →+* Ω) {A : MvPolynomial τ R} {M : ℕ}
    (h : A.IsHomogeneous M) {y : τ → Ω} {a b : O.ValueGroup} (ha : ∀ α ∈ A.support, O.valuation (ρ (A.coeff α)) ≤ a)
    (hb : ∀ i, O.valuation (y i) ≤ b) : O.valuation (eval₂ ρ y A) ≤ a * b ^ M := by
  rw [eval₂_eq]
  refine O.valuation.map_sum_le fun α s => ?_
  rw [map_mul, map_prod, ← h (mem_support_iff.1 s), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul' (ha α s) (Finset.prod_le_prod' fun i _ => by simpa using pow_le_pow_left' (hb i) (α i))
theorem eventually_germ_repr_sum {K : Type} [Field K] (s : Finset τ) (a : τ → Germ root_coroot_span K) :
    ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (∑ i ∈ s, a i) n = ∑ i ∈ s, exists_finite_level_representatives (a i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using representation_of_zero_constraints
  | insert i s h ih =>
    simp only [Finset.sum_insert h]
    filter_upwards [ih, representative_add (a i) (∑ i ∈ s, a i)] with n x y using y.trans (congrArg _ x)
variable [Fintype ι]
theorem reduction_mul_vec_2 {K : Type} [Field K] (g : Matrix ι ι (Germ root_coroot_span K)) (z : ι → Germ root_coroot_span K) :
    ∀ᶠ n in root_coroot_span, exi_110 n (g *ᵥ z) = g.map (exists_finite_level_representatives · n) *ᵥ exi_110 n z := by
  filter_upwards [eventually_all.2 fun i => eventually_germ_repr_sum Finset.univ fun j => g i j * z j,
    eventually_all.2 fun i => eventually_all.2 fun j => level_representative_mul (g i j) (z j)] with n x y
  exact _root_.funext fun i => (x i).trans (Finset.sum_congr rfl fun j _ => y i j)
theorem aeval_generic_det {K : Type} [Field K] [DecidableEq ι] {g : Matrix ι ι (Germ root_coroot_span K)} (h : g.det ≠ 0) :
    ∀ᶠ n in root_coroot_span, (g.map (exists_finite_level_representatives · n)).det ≠ 0 := by
  refine (eventually_forall_of_all_sequences (p := fun n x => x ≠ 0 → g.map (exists_finite_level_representatives · n) *ᵥ x ≠ 0) fun y => ?_).mono fun n a b =>
    (exists_mulVec_eq_zero_iff.2 b).elim fun x c => a x c.1 c.2
  rcases eq_or_ne y 0 with rfl | frame_residual
  · exact (representation_of_zero_constraints (K := K)).mono fun n a b => absurd (_root_.funext fun _ => a) b
  · filter_upwards [reduction_ne_zero_of_even fun z => h (exists_mulVec_eq_zero_iff.1 ⟨y, frame_residual, z⟩), reduction_mul_vec_2 g y] with n a b _ using b ▸ a
theorem aeval_mul_vec_transform {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L] {F G : ι → MvPolynomial ι k} {g : Matrix ι ι k}
    (h : ∀ y, exists_ball_eventually_regular F (g *ᵥ y) = g *ᵥ exists_ball_eventually_regular G y) (z : ι → L) :
    (fun i => aeval (g.map (algebraMap k L) *ᵥ z) (F i)) = g.map (algebraMap k L) *ᵥ fun i => aeval z (G i) := by
  have shifted_commutator_sandwich_eq_zero : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : ι → MvPolynomial ι k),
      (fun i => aeval z (∑ j, C (g i j) * A j)) = g.map (algebraMap k L) *ᵥ fun j => aeval z (A j) :=
    fun L _ _ z A => _root_.funext fun i => by simp [mulVec, dotProduct]
  have mul_106 : ∀ (L : Type) [Field L] [Algebra k L] (z : ι → L) (A : MvPolynomial ι k),
      aeval (g.map (algebraMap k L) *ᵥ z) A = aeval z (bind₁ (fun i => ∑ j, C (g i j) * X j) A) := fun L _ _ z A => by
    rw [aeval_bind₁, shifted_commutator_sandwich_eq_zero]; simp only [aeval_X]
  rw [← shifted_commutator_sandwich_eq_zero]
  exact _root_.funext fun i => (mul_106 L z _).trans (congrArg _ (MvPolynomial.funext fun y =>
    (mul_106 k y _).symm.trans ((congrFun (h y) i).trans (congrFun (shifted_commutator_sandwich_eq_zero k y G) i).symm)))

theorem homogeneous_system_coordinate_bound {D : ℕ → ℕ} {w : ℕ → ℝ} (p : AlgebraicCoordinateData D w) {R : Type} [Field R] [IsAlgClosed R] (ρ : R →+* Q)
    (hρ : ∀ a, ρ a ∈ weighted_product_bound D w) (G : ι → MvPolynomial ι R) {e : ℕ} (hG : ∀ i, (G i).IsHomogeneous e)
    (h : ∀ y : ι → R, (∀ i, eval y (G i) = 0) → y = 0) (z : ι → Q) : ∃ c : ℕ, ∀ᶠ n in root_coroot_span,
      e * affineHeight_1 (exi_110 n z) ≤ affineHeight_1 (exi_110 n fun i => eval₂ ρ z (G i)) + c * (D n : ℝ) ^ c * w n := by
  classical
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (congrArg (_ * ·) (ValuedFieldExtensions_6.affine_height_const (exists_finite_level_representatives 0 n))).trans_le (by simpa using ValuedFieldExtensions_6.affine_height_nonneg_2 _)⟩
  obtain ⟨M, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := E291425.exists_homogeneous_power_certificate G e hG h
  obtain ⟨ι', _, x, ⟨c, a1⟩, ⟨i₁, a2⟩, a3⟩ := derivation_embedding_induction p
    (Finset.univ.biUnion fun j : ι × ι => (q j.1 j.2).support.image fun α => ρ ((q j.1 j.2).coeff α)) fun a s => by
      obtain ⟨_, -, s⟩ := Finset.mem_biUnion.1 s
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 s
      exact (mem_weighted_bound_iff_representation p).1 (hρ _)
  have eva_104 : ∀ l, z l ^ (M + e) = ∑ i, eval₂ ρ z (q l i) * eval₂ ρ z (G i) := fun l => by
    simpa only [eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X] using (congrArg (eval₂ ρ z) (definable_formula_exists_arrays l)).symm
  obtain ⟨u, hu⟩ : ∃ u : ι → Q, ∀ i, eval₂ ρ z (G i) = u i := ⟨_, fun _ => rfl⟩
  simp only [hu] at eva_104 ⊢
  obtain ⟨l₀, analytic_at_of_local_condition⟩ := Function.ne_iff.1 z0
  have u0 : u ≠ 0 := fun s => pow_ne_zero (M + e) analytic_at_of_local_condition (by simp [eva_104, s])
  obtain ⟨B, hB⟩ := scaled_from_cols_weight_le.exists_eventual_valuation_bound z (fun j : ι' × ι => x j.1 * u j.2) z0 e 1 one_ne_zero fun O _ => by
    obtain ⟨l, -, hl : sup_coordinate_valuation O z = O.valuation (z l)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨l₀, Finset.mem_univ _⟩ fun i => O.valuation (z i)
    obtain ⟨j, -, hj : sup_coordinate_valuation O x = O.valuation (x j)⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => O.valuation (x i)
    have exi_122 : 0 < sup_coordinate_valuation O z := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 analytic_at_of_local_condition)).trans_le (valuation_le_sup_of_eq_coord O ⟨l₀, rfl⟩)
    rw [map_one, one_mul, pow_one]
    refine le_of_mul_le_mul_left ?_ (pow_pos exi_122 M)
    rw [← pow_add]
    refine ((congrArg (· ^ (M + e)) hl).trans (map_pow _ _ _).symm).trans_le ?_
    rw [eva_104]
    refine O.valuation.map_sum_le fun i _ => ?_
    rw [map_mul]
    refine (mul_le_mul' (valuation_eval_homogeneous_le O ρ (bracket_quadratic_form_le l i) (fun α s => valuation_le_sup_of_eq_coord O (a3 _ (Finset.mem_biUnion.2 ⟨(l, i), Finset.mem_univ _,
      Finset.mem_image_of_mem _ s⟩))) fun i => valuation_le_sup_of_eq_coord O ⟨i, rfl⟩) le_rfl).trans ?_
    rw [hj, mul_right_comm, ← map_mul, mul_comm]
    exact mul_le_mul' le_rfl (valuation_le_sup_of_eq_coord O ⟨(j, i), rfl⟩)
  obtain ⟨b, hb⟩ := exists_nat_ge B
  refine ⟨c + b, ?_⟩
  filter_upwards [a1, hB, p, reduction_ne_zero_of_even (Function.ne_iff.2 ⟨i₁, a2.trans_ne one_ne_zero⟩ : x ≠ 0), reduction_ne_zero_of_even u0,
    eventually_all.2 fun i : ι' × ι => level_representative_mul (x i.1) (u i.2)] with n h s p x0 u0 r
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := normalized_inverse_add d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  have k := (congrArg affineHeight_1 (_root_.funext r)).trans (ValuedFieldExtensions_6.affine_height_tensor x0 u0)
  rw [Nat.cast_one, one_mul] at s
  exact le_trans s ((congrArg (· + B) k).trans_le (by change _ ≤ affineHeight_1 (exi_110 n u) + _; linarith))

theorem ModularDivisibilityData.top {δ n : ℕ} (d : ModularDivisibilityData δ n) {g : Matrix (Fin 3) (Fin 3) base_field} (h : g.det ≠ 0) : ∃ z u : Fin 3 → base_field,
    n * (d.D : ℝ) ^ n * (d.τ + d.U / (δ : ℝ) ^ d.J) < affineHeight_1 z ∧ affineHeight_1 u ≤ affineHeight_1 z ∧ g *ᵥ u = d.f.up d.σ (g *ᵥ z) := by
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 3) base_field, γ.1 = g := ⟨.mkOfDetNeZero g h, rfl⟩
  obtain ⟨y, hy⟩ := not_forall.1 fun s => d.reduction_of_canonical_height_hypotheses ⟨γ⁻¹, s⟩
  obtain ⟨⟨a, b, c, lt, e⟩, hy⟩ := Classical.not_imp.1 hy
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := (Finset.range b).exists_max_image (fun j => affineHeight_1 ((γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j] y))
    ⟨a, Finset.mem_range.2 lt⟩
  simp only [Finset.mem_range] at derivation_coordinate_eq_sum deriv_eq_sub_base_value
  have k : ∀ v : Fin 3 → base_field, γ.1 *ᵥ ((γ⁻¹).1 *ᵥ v) = v := fun v => by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  refine ⟨_, (γ⁻¹).1 *ᵥ (d.f.up d.σ)^[j + 1] y, (not_le.1 hy).trans_le (deriv_eq_sub_base_value 0 (by omega)), ?_,
    by rw [k, k, Function.iterate_succ_apply']⟩
  rcases (Nat.succ_le_of_lt derivation_coordinate_eq_sum).eq_or_lt with rfl | s
  · rw [e, mulVec_smul]
    rcases eq_or_ne c 0 with rfl | c0
    · rw [zero_smul]
      exact (ValuedFieldExtensions_6.affine_height_const 0).trans_le (ValuedFieldExtensions_6.affine_height_nonneg_2 _)
    · exact (ValuedFieldExtensions_6.affine_height_smul _ c0).trans_le (deriv_eq_sub_base_value a lt)
  · exact deriv_eq_sub_base_value _ s

theorem local_valuation_transfer_of_bounds : number_field_polynomial_height_condition_6 := fun δ S f hf => by
  refine ⟨S.exists_adic_lifting_threshold_1, fun ⟨g, G, symmetric_shear_conjugation, hG, h_mem_2255, e⟩ => ?_⟩
  haveI := is_alg_closed_of_filtered_span S.exists_adic_lifting_threshold_1
  choose G₀ h₀ using fun i => exists_polynomial_over_subfield (h_mem_2255 i)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = g.map (algebraMap S.extended_coordinate_values Q) := ⟨_, rfl⟩
  have h_ne_zero_397 : γ.det ≠ 0 := fun s => symmetric_shear_conjugation ((algebraMap S.extended_coordinate_values Q).injective
    (((algebraMap S.extended_coordinate_values Q).map_det g).trans ((congrArg det hγ).symm.trans (s.trans (map_zero _).symm))))
  choose! z u a1 a2 a3 using fun n => (S.d n).top (g := γ.map (exists_finite_level_representatives · n))
  obtain ⟨Z, int_109⟩ := exists_germ_representatives z
  obtain ⟨c, hc⟩ := homogeneous_system_coordinate_bound S.algebraic_coordinate_data_adjusted ((algebraMap S.extended_coordinate_values Q).comp S.exists_adic_lifting_threshold.subtype) (fun a => a.2) G₀
    (fun i => IsHomogeneous.of_map S.exists_adic_lifting_threshold.subtype.injective (h₀ i ▸ hG.hom i)) (fun y s => _root_.funext fun i =>
      Subtype.ext (congrFun (hG.common_zero_eq_zero (S.exists_adic_lifting_threshold.subtype ∘ y) fun j => by rw [← h₀, ← MvPolynomial.map_eval, s, map_zero]) i)) Z
  have k := aeval_mul_vec_transform e Z
  rw [← hγ, show (fun i => aeval Z (G i)) = fun i => eval₂ ((algebraMap S.extended_coordinate_values Q).comp S.exists_adic_lifting_threshold.subtype) Z (G₀ i) from
    _root_.funext fun i => by rw [← h₀, aeval_def, eval₂_map]] at k
  generalize (fun i => eval₂ ((algebraMap S.extended_coordinate_values Q).comp S.exists_adic_lifting_threshold.subtype) Z (G₀ i)) = W at k hc
  have : ∀ᶠ n in root_coroot_span, False := by
    filter_upwards [hc, int_109, aeval_generic_det h_ne_zero_397, reduction_mul_vec_2 γ Z, reduction_mul_vec_2 γ W, hf.2, uniform_threshold_of_eventually c, S.algebraic_coordinate_data_adjusted,
      eventually_all.2 fun i => S.eval_sequence_specialization (γ *ᵥ Z) (f.F i)] with n evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 ideal_polynomial_data hlo_149 assemble_block_matrix
    have shifted_commutator_sandwich_eq_zero : γ.map (exists_finite_level_representatives · n) *ᵥ exi_110 n W = γ.map (exists_finite_level_representatives · n) *ᵥ u n := by
      rw [← auxiliary_height_bound, ← k, a3 n def_100, ← blm_100, ← par_102]
      exact _root_.funext fun i => (assemble_block_matrix i).trans (by rw [polynomial_matrix_data_1, eval_map]; rfl)
    rw [blm_100, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 def_100.isUnit) shifted_commutator_sandwich_eq_zero] at evr_100
    have d1 : (1 : ℝ) ≤ (S.d n).D := Nat.one_le_cast.2 hlo_149.1
    have d2 : (2 : ℝ) ≤ f.d := by exact_mod_cast hG.two
    have wei_121 := zero_le_one.trans hlo_149.2
    have : c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) ≤
      n * ((S.d n).D : ℝ) ^ n * ((S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) := by gcongr
    have := mul_le_mul_of_nonneg_right d2 (ValuedFieldExtensions_6.affine_height_nonneg_2 (z n))
    linarith [a1 n def_100, a2 n def_100]
  exact this.exists.elim fun _ => id

end
end AlgebraicCoordinates_1.admissible_local_sections
