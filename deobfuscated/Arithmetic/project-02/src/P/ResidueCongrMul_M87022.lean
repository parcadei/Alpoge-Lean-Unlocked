module
public import P.DerivationRankConditions_M67838
public import P.PolynomialSizeBoundsMono_M20204

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.is_independent_mod_prime
open Matrix Height w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

private theorem transfer_of_surjective_reindexing {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, hx]

theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [transfer_of_surjective_reindexing z hx, transfer_of_surjective_reindexing z hy, transfer_of_surjective_reindexing z (add_mem hx hy), ← map_add]
  rfl

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [transfer_of_surjective_reindexing z hx, transfer_of_surjective_reindexing z hy, transfer_of_surjective_reindexing z (mul_mem hx hy), ← map_mul]
  rfl

private theorem place_val_zero : z.val 0 = 0 := by
  rw [transfer_of_surjective_reindexing z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_100 : z.val 1 = 1 := by
  rw [transfer_of_surjective_reindexing z z.A.one_mem]
  exact map_one z.φ

theorem place_val_linear_combination {σ : Type} (s : Finset σ) (x : σ → K) (hx : ∀ i ∈ s, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using place_val_zero z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      has_value_at_add z (hx i (Finset.mem_insert_self i s)) (z.A.sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]

theorem map_inv_of_mem {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (place_val_zero z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← residue_congr_mul z hx hx', mul_inv_cancel₀ hx0, val_100 z]
end Values

private theorem val_aeval_div (𝒢 : Germ ℚ) {x y : 𝒢.K} (hx : x ∈ 𝒢.z.A) (hy : y ∈ 𝒢.z.A) (h : 𝒢.z.val y ≠ 0) :
    x / y ∈ 𝒢.z.A ∧ 𝒢.z.val (x / y) = 𝒢.z.val x / 𝒢.z.val y := by
  have hy' := 𝒢.isLocal y hy h
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨mul_mem hx hy', by rw [residue_congr_mul _ hx hy', map_inv_of_mem _ hy hy' h]⟩

private theorem finite_derivation_apply {K σ : Type} [Field K] [CharZero K] (s : Finset σ) (c : σ → K)
    (w : σ → Derivation ℚ K K) (x : K) : (∑ k ∈ s, c k • w k) x = ∑ k ∈ s, c k * w k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.GermEmbedding 𝒢')

theorem embedding_mem_and_val_eq {y : 𝒢.K} (hy : y ∈ 𝒢.z.A) : ε.j y ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j y) = 𝒢.z.val y := by
  obtain ⟨h₁, h₂⟩ := ε.val y hy
  exact ⟨h₁, by simpa using h₂⟩

variable {a X L r : ℕ} {ι : Type} [Fintype ι] {n : ℕ} (f : ι → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K)
  (v' : Fin r ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K)

private theorem derivation_algebraic_size_bound (h_loc_8440 : absolute_value_integral_condition) (hR : 𝒢.ArithmeticScaleConditions a X L 2) (wed_100 : 𝒢.IndependentTriple X L v) (hf : 𝒢.ScaleSeparationBounds a X L f)
    (k : Fin r) (l : ι) :
    v k (f l) / f l ∈ 𝒢.z.A ∧ 𝒢.z.val (v k (f l) / f l) = 𝒢.z.val (v k (f l)) / 𝒢.z.val (f l) :=
  val_aeval_div 𝒢 ((h_loc_8440 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v k) hR (hf.2 l).1 (wed_100.2 k)).1 (hf.2 l).1.1 (hf.2 l).2

omit [Fintype ι] in
private theorem log_derivative_matrix_map (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) :
    (Matrix.of fun k b => v' (.inl k) (ε.j (f (I b))) / ε.j (f (I b))) =
      ε.j.mapMatrix (Matrix.of fun k b => v k (f (I b)) / f (I b)) := by
  ext k b
  simp [hlift, map_div₀]

private theorem det_log_derivative_minor_ne_zero (h_loc_8440 : absolute_value_integral_condition) (hR : 𝒢.ArithmeticScaleConditions a X L 2) (wed_100 : 𝒢.IndependentTriple X L v)
    (hf : 𝒢.ScaleSeparationBounds a X L f) (dif_105 : (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I).det ≠ 0) :
    (Matrix.of fun k b => v k (f (I b)) / f (I b)).det ≠ 0 := by
  have hm := fun k b => derivation_algebraic_size_bound f v h_loc_8440 hR wed_100 hf k (I b)
  let N : Matrix (Fin r) (Fin r) 𝒢.z.A := Matrix.of fun k b => ⟨_, (hm k b).1⟩
  have h₁ : (Matrix.of fun k b => v k (f (I b)) / f (I b)) = 𝒢.z.A.subtype.mapMatrix N := by
    ext k b
    rfl
  have h₂ : jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I = 𝒢.z.φ.mapMatrix N := by
    ext k b
    simp only [jacobian_minor, Germ.exists_complementary_rank_minor, Matrix.of_apply, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, N]
    rw [← transfer_of_surjective_reindexing _ (hm k b).1]
    exact (hm k b).2.symm
  intro h₀
  rw [h₁, ← RingHom.map_det] at h₀
  have hN : N.det = 0 := by simpa using h₀
  apply dif_105
  rw [h₂, ← RingHom.map_det, hN, map_zero]

theorem jacobian_minor_det_ne_zero_1 (h_loc_8440 : absolute_value_integral_condition) (hR : 𝒢.ArithmeticScaleConditions a X L 2) (wed_100 : 𝒢.IndependentTriple X L v) (hf : 𝒢.ScaleSeparationBounds a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (dif_105 : (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I).det ≠ 0) :
    (Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))).det ≠ 0 := by
  rw [log_derivative_matrix_map ε f I v v' hlift, ← RingHom.map_det]
  exact (map_ne_zero ε.j).2 (det_log_derivative_minor_ne_zero f I v h_loc_8440 hR wed_100 hf dif_105)

omit [Fintype ι] in
private theorem logarithmic_matrix_mul_vec (g : Fin r → 𝒢'.K) (k : Fin r) :
    reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I) g (v' (.inl k)) =
      ((Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))) *ᵥ g) k := by
  simp only [reflected_polynomial_derivation_bound, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem reflected_derivation_of_integral_coordinates (h_loc_8440 : absolute_value_integral_condition) (hR : 𝒢.ArithmeticScaleConditions a X L 2) (wed_100 : 𝒢.IndependentTriple X L v) (hf : 𝒢.ScaleSeparationBounds a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (g : Fin r → 𝒢'.K) (hg : ∀ b, g b ∈ 𝒢'.z.A) (a : Fin r) :
    reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I) g (v' (.inl a)) ∈ 𝒢'.z.A ∧
      𝒢'.z.val (reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I) g (v' (.inl a))) =
        (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I *ᵥ (𝒢'.z.val ∘ g)) a := by
  have hm := fun b => derivation_algebraic_size_bound f v h_loc_8440 hR wed_100 hf a (I b)
  have heq : reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I) g (v' (.inl a)) = ∑ b, g b * ε.j (v a (f (I b)) / f (I b)) := by
    simp only [reflected_polynomial_derivation_bound, Function.comp_apply, hlift, map_div₀]
  have hmem : ∀ b ∈ Finset.univ, g b * ε.j (v a (f (I b)) / f (I b)) ∈ 𝒢'.z.A :=
    fun b _ => mul_mem (hg b) (embedding_mem_and_val_eq ε (hm b).1).1
  rw [heq]
  refine ⟨𝒢'.z.A.sum_mem hmem, ?_⟩
  rw [place_val_linear_combination _ _ _ hmem]
  simp only [Matrix.mulVec, dotProduct, jacobian_minor, Germ.exists_complementary_rank_minor, Matrix.of_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [residue_congr_mul _ (hg b) (embedding_mem_and_val_eq ε (hm b).1).1, (embedding_mem_and_val_eq ε (hm b).1).2, (hm b).2, mul_comm]

theorem nonzero_jacobian_minor_coordinate_estimate (h_loc_8440 : absolute_value_integral_condition) (hR : 𝒢.ArithmeticScaleConditions a X L 2) (wed_100 : 𝒢.IndependentTriple X L v)
    (hf : 𝒢.ScaleSeparationBounds a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (dif_105 : (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I).det ≠ 0) (y : Fin r → 𝒢'.K) :
    ∃ d ∈ Submodule.span 𝒢'.K (Set.range v'), ∀ i, d (ε.j (f (I i))) / ε.j (f (I i)) = y i := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have h_loc_14830 : IsUnit M.det := isUnit_iff_ne_zero.2 (jacobian_minor_det_ne_zero_1 ε f I v v' h_loc_8440 hR wed_100 hf hlift dif_105)
  set c := y ᵥ* M⁻¹
  refine ⟨∑ k, c k • v' (.inl k),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun i => ?_⟩
  have hc : c ᵥ* M = y := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M h_loc_14830, Matrix.vecMul_one]
  rw [← hc, finite_derivation_apply, Finset.sum_div]
  simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, mul_div_assoc]

theorem nonzero_minor_pairing_estimate (h_loc_8440 : absolute_value_integral_condition) (hR : 𝒢.ArithmeticScaleConditions a X L 2) (wed_100 : 𝒢.IndependentTriple X L v)
    (hf : 𝒢.ScaleSeparationBounds a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (dif_105 : (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I).det ≠ 0) (γ g : Fin r → 𝒢'.K)
    (h : ∀ a, reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I) γ (v' (.inl a)) = reflected_polynomial_derivation_bound (ε.j ∘ f ∘ I) g (v' (.inl a))) : γ = g := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have h_loc_14830 : IsUnit M.det := isUnit_iff_ne_zero.2 (jacobian_minor_det_ne_zero_1 ε f I v v' h_loc_8440 hR wed_100 hf hlift dif_105)
  have h_loc_24619 : M *ᵥ γ = M *ᵥ g := funext fun k => by
    rw [hM, ← logarithmic_matrix_mul_vec ε f I v', ← logarithmic_matrix_mul_vec ε f I v', h k]
  calc γ = M⁻¹ *ᵥ (M *ᵥ γ) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M h_loc_14830, Matrix.one_mulVec]
    _ = g := by rw [h_loc_24619, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M h_loc_14830, Matrix.one_mulVec]

theorem vanishing_coordinate_jacobian_estimate (h_loc_8440 : absolute_value_integral_condition) (hR : 𝒢.ArithmeticScaleConditions a X L 2) (wed_100 : 𝒢.IndependentTriple X L v)
    (hf : 𝒢.ScaleSeparationBounds a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hnew : ∀ y i, v' (.inr i) (ε.j y) = 0)
    (dif_105 : (jacobian_minor (𝒢.z.val ∘ f) (𝒢.exists_complementary_rank_minor v f) I).det ≠ 0) {τ : Type} (c : τ → 𝒢'.K)
    (hc : ∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) (d : Derivation ℚ 𝒢'.K 𝒢'.K)
    (hd : d ∈ Submodule.span 𝒢'.K (Set.range v')) (transformed_vector_eigenvalue : ∀ i, d (ε.j (f (I i))) = 0) (hdc : ∀ i, d (c i) = 0) :
    d = 0 := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have h_loc_14830 : IsUnit M.det := isUnit_iff_ne_zero.2 (jacobian_minor_det_ne_zero_1 ε f I v v' h_loc_8440 hR wed_100 hf hlift dif_105)
  obtain ⟨coef, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hd
  have happ : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = ∑ k, coef (.inl k) * v' (.inl k) (ε.j x) := by
    intro x
    rw [finite_derivation_apply, Fintype.sum_sum_type]
    simp [hnew]
  have house_zero_2 : (coef ∘ Sum.inl) ᵥ* M = 0 := funext fun i => by
    simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, Function.comp_apply, Pi.zero_apply, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [← happ, transformed_vector_eigenvalue i, zero_div]
  have hinl : coef ∘ Sum.inl = 0 := by
    rw [← Matrix.vecMul_one (coef ∘ Sum.inl), ← Matrix.mul_nonsing_inv M h_loc_14830, ← Matrix.vecMul_vecMul, house_zero_2,
      Matrix.zero_vecMul]
  have h_loc_5765 : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = 0 := by
    intro x
    rw [happ]
    exact Finset.sum_eq_zero fun k _ => by simp [show coef (.inl k) = 0 from congrFun hinl k]
  refine PolynomialSubstitution_25.derivation_constraint_of_etale h_loc_8440 𝒢' _ fun k => ?_
  by_cases hk : k ∈ Set.range ε.e
  · obtain ⟨i, rfl⟩ := hk
    rw [ε.coord]
    exact h_loc_5765 _
  · obtain ⟨t, ht⟩ := hc k hk
    rw [← ht]
    exact hdc t

section DifferentialExactness
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (t g : κ → K)

private theorem derivation_pairing_add (x y : Derivation ℚ K K) : reflected_polynomial_derivation_bound t g (x + y) = reflected_polynomial_derivation_bound t g x + reflected_polynomial_derivation_bound t g y := by
  simp only [reflected_polynomial_derivation_bound, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

private theorem derivation_pairing_smul (c : K) (x : Derivation ℚ K K) : reflected_polynomial_derivation_bound t g (c • x) = c * reflected_polynomial_derivation_bound t g x := by
  simp only [reflected_polynomial_derivation_bound, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem reflected_derivation_bound_zero : reflected_polynomial_derivation_bound t g 0 = 0 := by
  simp [reflected_polynomial_derivation_bound]
end DifferentialExactness

theorem derivation_span_congr {K κ κ' μ : Type} [Field K] [CharZero K] [Fintype κ] [Fintype κ'] (t g : κ → K)
    (t' g' : κ' → K) (e : μ → Derivation ℚ K K) (h : ∀ m, reflected_polynomial_derivation_bound t g (e m) = reflected_polynomial_derivation_bound t' g' (e m))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range e)) : reflected_polynomial_derivation_bound t g d = reflected_polynomial_derivation_bound t' g' d := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact h m
  | zero => rw [reflected_derivation_bound_zero, reflected_derivation_bound_zero]
  | add x y _ _ hx hy => rw [derivation_pairing_add, derivation_pairing_add, hx, hy]
  | smul c x _ hx => rw [derivation_pairing_smul, derivation_pairing_smul, hx]

theorem mem_range_or_succ_mem_range {K ι κ : Type} [Field K] [Fintype κ] [DecidableEq κ] {R : ℕ} (hR : 0 < R)
    (f : ι → K) (γ : κ → K) (l : κ) (hl : γ l = 1) (h : field_family_pair_condition R f γ) (i : κ) (hi : i ≠ l) :
    γ i ∈ Set.range f ∨ γ i + 1 ∈ Set.range f := by
  have h₁ := h l (fun j => if j = i then 1 else 0) fun j => by split_ifs <;> (simp; try omega)
  have h₂ := h l (fun j => (if j = i then 1 else 0) + if j = l then 1 else 0) fun j => by
    by_cases hji : j = i
    · subst hji
      simp [hi]
      omega
    · by_cases hjl : j = l <;> (simp [hji, hjl, Ne.symm hi]; try omega)
  simp only [hl, div_one, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Int.cast_add, add_mul, Finset.sum_add_distrib] at h₁ h₂
  rcases h₁ with h₁ | h₁
  · right
    rcases h₂ with h₂ | h₂
    · rw [h₁, zero_add] at h₂
      exact absurd h₂ one_ne_zero
    · exact h₂
  · exact Or.inl h₁

end w_arith.V.number_field_polynomial_2.is_independent_mod_prime
