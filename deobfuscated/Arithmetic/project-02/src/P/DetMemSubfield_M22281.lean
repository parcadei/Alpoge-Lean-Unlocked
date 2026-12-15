import P.Algebraic_M91589

noncomputable section

open Finset

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

private lemma derivation_eq_sum_of_differential_eq (E : Derivation k K K) {w : K} {c z : Fin n → K}
    (h : KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) :
    E w = ∑ i, c i * E (z i) := by
  have := congrArg E.liftKaehlerDifferential h
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D] using this

private lemma derivation_eq_zero_of_spanning {y : Fin d → K} {A : Subalgebra k K} [IsFractionRing A K]
    {z : Fin n → K} {a : Fin n → ℕ} (hc : DifferentialSpanningFamily k y A z a) (E : Derivation k K K)
    (hE : ∀ i, E (z i) = 0) : E = 0 := by
  have hA : ∀ w ∈ A, E w = 0 := by
    intro w hw
    obtain ⟨c, -, h_loc_8932⟩ := hc.span w hw
    simp [derivation_eq_sum_of_differential_eq E h_loc_8932, hE]
  ext x
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective A x
  simp [Derivation.leibniz_div, hA _ u.2, hA _ v.2]

private lemma derivative_det_ne_zero_of_spanning {y : Fin d → K} {A : Subalgebra k K} [IsFractionRing A K]
    (D : Module.Basis (Fin n) K (Derivation k K K)) {z : Fin n → K} {a : Fin n → ℕ}
    (hc : DifferentialSpanningFamily k y A z a) : exists_section_derivative_matrix D z ≠ 0 := by
  intro h0
  obtain ⟨v, wed_100, h_loc_24619⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (show (Matrix.of fun i j => D j (z i)).det = 0 from h0)
  apply wed_100
  have hE : (∑ j, v j • D j) = 0 := by
    apply derivation_eq_zero_of_spanning hc
    intro i
    have := congrFun h_loc_24619 i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  funext j
  exact Fintype.linearIndependent_iff.mp D.linearIndependent v hE j

private lemma exists_dual_derivations {z : Fin n → K} (D : Fin n → Derivation k K K)
    (h : exists_section_derivative_matrix D z ≠ 0) : ∃ δ : Fin n → Derivation k K K, ∀ i m, δ i (z m) = if m = i then 1 else 0 := by
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D j (z i) with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  refine ⟨fun i => ∑ j, M⁻¹ j i • D j, fun i m => ?_⟩
  have := congrFun (congrFun (Matrix.mul_nonsing_inv M hu) m) i
  simpa [Matrix.mul_apply, Matrix.one_apply, hM, mul_comm] using this

private lemma dual_derivations_mem {y : Fin d → K} {A : Subalgebra k K} {z : Fin n → K} {a : Fin n → ℕ}
    (hc : DifferentialSpanningFamily k y A z a) {δ : Fin n → Derivation k K K}
    (hδ : ∀ i m, δ i (z m) = if m = i then 1 else 0) {w : K} (hw : w ∈ A) :
    (∀ i, δ i w ∈ A) ∧ ∀ E : Derivation k K K, E w = ∑ i, δ i w * E (z i) := by
  obtain ⟨c, h_loc_24499, h_loc_8932⟩ := hc.span w hw
  have key : ∀ i, δ i w = c i := fun i => by
    rw [derivation_eq_sum_of_differential_eq (δ i) h_loc_8932]
    simp [hδ]
  exact ⟨fun i => key i ▸ h_loc_24499 i, fun E => by simp_rw [key]; exact derivation_eq_sum_of_differential_eq E h_loc_8932⟩

private lemma det_mem_subfield {A : Subalgebra k K} (C : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, C i j ∈ A) : C.det ∈ A := by
  have := RingHom.map_det (algebraMap A K) (Matrix.of fun i j => (⟨C i j, h i j⟩ : A))
  have e : (algebraMap A K).mapMatrix (Matrix.of fun i j => (⟨C i j, h i j⟩ : A)) = C := by
    ext; rfl
  rw [e] at this
  rw [← this]
  exact SetLike.coe_mem _

private lemma difference_product_smul (r : K) (x : Fin d → K) :
    field_tower_derivation_property_of_uniformity (fun j => r * x j) = r ^ (∑ i : Fin d, (univ.erase i).card) * field_tower_derivation_property_of_uniformity x := by
  simp only [field_tower_derivation_property_of_uniformity, ← mul_sub, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

private lemma difference_product_ne_zero {x : Fin d → K} (hx : Function.Injective x) : field_tower_derivation_property_of_uniformity x ≠ 0 := by
  simp only [field_tower_derivation_property_of_uniformity, prod_ne_zero_iff, mem_univ, mem_erase, ne_eq, sub_eq_zero]
  intro i _ j hji h
  exact hji.1 (hx h).symm

private lemma derivation_prod_pow_1 (E : Derivation k K K) (x : Fin n → K) (b : Fin n → ℕ)
    (hx : ∀ i, x i ≠ 0) : E (∏ i, x i ^ b i) = (∏ i, x i ^ b i) * ∑ i, b i * E (x i) / x i := by
  suffices ∀ s : Finset (Fin n),
      E (∏ i ∈ s, x i ^ b i) = (∏ i ∈ s, x i ^ b i) * ∑ i ∈ s, b i * E (x i) / x i from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, Derivation.leibniz, ih, Derivation.leibniz_pow]
    have hxj := hx j
    rcases hb : b j with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

private lemma ratio_of_spanning_products_mem {y : Fin d → K} (hy : Function.Injective y) {A : Subalgebra k K}
    {z z' : Fin n → K} {a a' : Fin n → ℕ} (hc : DifferentialSpanningFamily k y A z a) (hc' : DifferentialSpanningFamily k y A z' a') :
    (∏ i, z' i ^ a' i) / ∏ i, z i ^ a i ∈ A := by
  obtain ⟨l, hl, -, h1, -⟩ := hc.monomial
  obtain ⟨l', hl', h_mem_2519, -, h2'⟩ := hc'.monomial
  have hinj : Function.Injective fun j => y j / y l := fun i j h => hy ((div_left_inj' hl).mp h)
  have hg0 := difference_product_ne_zero hinj
  have hP : ∏ i, z i ^ a i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc.mem i).2
  have hr0 : y l / y l' ≠ 0 := div_ne_zero hl hl'
  have hg : field_tower_derivation_property_of_uniformity (fun j => y j / y l') =
      (y l / y l') ^ (∑ i : Fin d, (univ.erase i).card) * field_tower_derivation_property_of_uniformity (fun j => y j / y l) := by
    rw [← difference_product_smul]
    congr 1
    funext j
    field_simp
  have e : (∏ i, z' i ^ a' i) / ∏ i, z i ^ a i = (∏ i, z' i ^ a' i) / field_tower_derivation_property_of_uniformity (fun j => y j / y l') *
      (y l / y l') ^ (∑ i : Fin d, (univ.erase i).card) * (field_tower_derivation_property_of_uniformity (fun j => y j / y l) / ∏ i, z i ^ a i) := by
    rw [hg]
    field_simp
  rw [e]
  exact mul_mem (mul_mem h2' (pow_mem (h_mem_2519 l) _)) h1

private lemma div_mem_of_sum_div_mem {y : Fin d → K} {A : Subalgebra k K} {z : Fin n → K}
    {a : Fin n → ℕ} (hc : DifferentialSpanningFamily k y A z a) {t : Fin n → K} (ht : ∀ m, t m ∈ A)
    (hS : ∑ m, t m / z m ∈ A) (j : Fin n) : t j / z j ∈ A := by
  apply hc.coprime j (t j) (ht j)
  have e2 : ∑ m ∈ univ.erase j, t m / z m * ∏ p ∈ univ.erase j, z p =
      ∑ m ∈ univ.erase j, t m * ∏ p ∈ (univ.erase j).erase m, z p := by
    refine sum_congr rfl fun m hm => ?_
    rw [← mul_prod_erase _ _ hm]
    field_simp [(hc.mem m).2]
  have e : t j * (∏ m ∈ univ.erase j, z m) / z j = (∑ m, t m / z m) * (∏ m ∈ univ.erase j, z m) -
      ∑ m ∈ univ.erase j, t m * ∏ p ∈ (univ.erase j).erase m, z p := by
    rw [← e2, ← add_sum_erase (s := univ) (f := fun m => t m / z m) (mem_univ j), add_mul, sum_mul]
    ring
  rw [e]
  exact sub_mem (mul_mem hS (prod_mem fun m _ => (hc.mem m).1))
    (sum_mem fun m _ => mul_mem (ht m) (prod_mem fun p _ => (hc.mem p).1))

theorem matrix_field_identity : valuation_comparison_condition_21 := by
  intro k K _ _ _ _ n d y A _ D z z' a a' hy hc hc'
  have blo_104 := derivative_det_ne_zero_of_spanning D hc
  obtain ⟨δ, hδ⟩ := exists_dual_derivations (⇑D) blo_104
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := fun w (hw : w ∈ A) => dual_derivations_mem hc hδ hw
  set C : Matrix (Fin n) (Fin n) K := Matrix.of fun m i => δ i (z' m) with hC
  have hCA : ∀ m i, C m i ∈ A := fun m i => (parabolic_lie_automorphism_exp_of_nilpotent_ad _ (hc'.mem m).1).1 i
  have hM : exists_section_derivative_matrix D z' = C.det * exists_section_derivative_matrix D z := by
    unfold exists_section_derivative_matrix
    rw [← Matrix.det_mul]
    congr 1
    ext m j
    simp [C, Matrix.mul_apply, (parabolic_lie_automorphism_exp_of_nilpotent_ad _ (hc'.mem m).1).2 (D j)]
  refine ⟨blo_104, by rw [hM, mul_div_cancel_right₀ _ blo_104]; exact det_mem_subfield C hCA, ?_⟩
  set ρ : Fin n → K := fun i => if 0 < a i then z i else 1 with h_loc_19799
  set ρ' : Fin n → K := fun i => if 0 < a' i then z' i else 1 with h_arg_3765
  have h_loc_3489 : exists_mul_representative a z = ∏ i, ρ i := prod_filter _ _
  have h_loc_13684 : exists_mul_representative a' z' = ∏ i, ρ' i := prod_filter _ _
  have h_lt_505 : ∀ i, ρ i ≠ 0 := fun i => by
    simp only [h_loc_19799]; split_ifs
    exacts [(hc.mem i).2, one_ne_zero]
  have h_loc_12009 : ∀ i, ρ' i ≠ 0 := fun i => by
    simp only [h_arg_3765]; split_ifs
    exacts [(hc'.mem i).2, one_ne_zero]
  have h_le_5125 : ∀ i, ρ i ∈ A := fun i => by
    simp only [h_loc_19799]; split_ifs
    exacts [(hc.mem i).1, one_mem _]
  have hP : ∏ i, z i ^ a i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc.mem i).2
  have hP' : ∏ i, z' i ^ a' i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hc'.mem i).2
  have hf := ratio_of_spanning_products_mem hy hc hc'
  have hf' := ratio_of_spanning_products_mem hy hc' hc
  have key : ∀ m i, 0 < a' m → δ i (z' m) * ρ i / z' m ∈ A := by
    intro m i ha'
    set E : Derivation k K K := ρ i • δ i with h_loc_18443
    have h_loc_23993 : ∀ w, E w = ρ i * δ i w := fun w => by simp [h_loc_18443]
    have h_loc_3274 : ∀ w ∈ A, E w ∈ A := fun w hw => by
      rw [h_loc_23993]; exact mul_mem (h_le_5125 i) ((parabolic_lie_automorphism_exp_of_nilpotent_ad w hw).1 i)
    have h_le_110 : E (∏ j, z j ^ a j) / ∏ j, z j ^ a j = a i * ρ i / z i := by
      rw [derivation_prod_pow_1 E z a fun j => (hc.mem j).2, mul_div_cancel_left₀ _ hP]
      simp [h_loc_23993, hδ, ite_div]
    have h_loc_18805 : (a i : K) * ρ i / z i ∈ A := by
      by_cases hai : 0 < a i
      · have : (a i : K) * ρ i / z i = a i := by
          simp only [h_loc_19799, hai, ↓reduceIte]; field_simp [(hc.mem i).2]
        rw [this]; exact natCast_mem _ _
      · have : a i = 0 := by omega
        simp [this]
    have hS : ∑ j, (a' j : K) * E (z' j) / z' j ∈ A := by
      have h_loc_15559 := E.leibniz ((∏ j, z' j ^ a' j) / ∏ j, z j ^ a j) (∏ j, z j ^ a j)
      rw [div_mul_cancel₀ _ hP, smul_eq_mul, smul_eq_mul] at h_loc_15559
      have e : ∑ j, (a' j : K) * E (z' j) / z' j = E (∏ j, z j ^ a j) / (∏ j, z j ^ a j) +
          E ((∏ j, z' j ^ a' j) / ∏ j, z j ^ a j) * ((∏ j, z j ^ a j) / ∏ j, z' j ^ a' j) := by
        rw [← mul_div_cancel_left₀ (∑ j, (a' j : K) * E (z' j) / z' j) hP',
          ← derivation_prod_pow_1 E z' a' fun j => (hc'.mem j).2, h_loc_15559]
        field_simp
      rw [e, h_le_110]
      exact add_mem h_loc_18805 (mul_mem (h_loc_3274 _ hf) hf')
    have ht := div_mem_of_sum_div_mem hc' (t := fun j => (a' j : K) * E (z' j))
      (fun j => mul_mem (natCast_mem _ _) (h_loc_3274 _ (hc'.mem j).1)) hS m
    have log_height_nat_cast_le_finrank_mul : ((a' m : ℕ) : K) ≠ 0 := by
      rw [← map_natCast (algebraMap k K)]
      exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ha'.ne')
    have hinv : ((a' m : ℕ) : K)⁻¹ ∈ A := by
      rw [← map_natCast (algebraMap k K), ← map_inv₀]
      exact Subalgebra.algebraMap_mem _ _
    have e : δ i (z' m) * ρ i / z' m = ((a' m : ℕ) : K)⁻¹ * ((a' m : K) * E (z' m) / z' m) := by
      rw [h_loc_23993]; field_simp
    rw [e]
    exact mul_mem hinv ht
  have entry : ∀ m i, (ρ' m)⁻¹ * C m i * ρ i ∈ A := by
    intro m i
    by_cases ha' : 0 < a' m
    · have e : (ρ' m)⁻¹ * C m i * ρ i = δ i (z' m) * ρ i / z' m := by
        simp only [h_arg_3765, ha', ↓reduceIte, hC, Matrix.of_apply]; field_simp [(hc'.mem m).2]
      rw [e]; exact key m i ha'
    · simp only [h_arg_3765, ha', ↓reduceIte, inv_one, one_mul]
      exact mul_mem (hCA m i) (h_le_5125 i)
  have lie_adjoint_matrix : exists_section_derivative_matrix D z' / exists_mul_representative a' z' / (exists_section_derivative_matrix D z / exists_mul_representative a z) =
      (Matrix.diagonal (fun m => (ρ' m)⁻¹) * C * Matrix.diagonal ρ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hM, h_loc_3489, h_loc_13684,
      prod_inv_distrib]
    have h1 : ∏ i, ρ i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => h_lt_505 i
    have h2 : ∏ i, ρ' i ≠ 0 := prod_ne_zero_iff.mpr fun i _ => h_loc_12009 i
    field_simp
  rw [lie_adjoint_matrix]
  apply det_mem_subfield
  intro m i
  simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using entry m i

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
