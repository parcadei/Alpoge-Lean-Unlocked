import P.WittFiltrationFinsetProd_M55407
import P.TranslatedFrame_M19585

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I →
    Matrix (Fin g) (Fin g) ℂ}

def assembled_period_matrix (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ :=
  (blockDiagonal Ω).submatrix ε ε

def translated_frame_estimate_of_separation {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
private theorem dot_product_eq_sum_blocks {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

private theorem reindex_block_diagonal_mul_vec {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R)
    (x : Fin h →
    R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k =>
      x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
private theorem exists_frame_of_coordinates {R : Type} (x : I → (Fin g → R) × (Fin g → R)) :
    ∃ a, ∀ i, translated_frame_estimate_of_separation ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [translated_frame_estimate_of_separation]⟩

omit [Fintype I] [DecidableEq I] in
private theorem frame_nondegenerate_iff (a : matrix_parameter_space (Fin h)) :
    a ∈ prime_matrix_lattice (Fin h) ↔ ∀ i, translated_frame_estimate_of_separation ε i a ∈ prime_matrix_lattice (Fin g) := by
  simp only [prime_matrix_lattice, translated_frame_estimate_of_separation, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
    forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem adjoint_orbit_approximation_reindex (h_mem_2487 : ∀ i, is_period_matrix (Ω i)) :
    is_period_matrix (assembled_period_matrix ε Ω) := by
  have hs : (assembled_period_matrix ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (h_mem_2487 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by
    simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (assembled_period_matrix ε Ω).map Complex.im = (blockDiagonal fun i =>
    (Ω i).map Complex.im).submatrix ε ε := by
    rw [assembled_period_matrix, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, dot_product_eq_sum_blocks ε]
  simp only [reindex_block_diagonal_mul_vec]
  refine Finset.sum_pos' (fun i _ => (h_mem_2487 i).2.posSemidef.dotProduct_mulVec_nonneg fun k =>
    x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (h_mem_2487 _).2.dotProduct_mulVec_pos (x := fun k =>
      x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem translated_frame_separation_estimate (a b : matrix_parameter_space (Fin h)) :
    matrix_parameter_pairing a b = ∑ i, matrix_parameter_pairing (translated_frame_estimate_of_separation ε i a) (translated_frame_estimate_of_separation ε i b) := by
  simp only [matrix_parameter_pairing, dot_product_eq_sum_blocks ε a.1, dot_product_eq_sum_blocks ε a.2,
    Finset.sum_sub_distrib, translated_frame_estimate_of_separation]

omit [DecidableEq I] in
private theorem real_pairing_eq_sum (a b : period_coordinate_space (Fin h)) :
    real_pairing a b = ∑ i, real_pairing (translated_frame_estimate_of_separation ε i a) (translated_frame_estimate_of_separation ε i b) := by
  simp only [real_pairing, dot_product_eq_sum_blocks ε a.1, dot_product_eq_sum_blocks ε a.2,
    Finset.sum_sub_distrib, translated_frame_estimate_of_separation]

omit [DecidableEq I] in
private theorem complex_phase_sum_1 (t : I → ℂ) : complex_phase (∑ i, t i) = ∏ i, complex_phase (t i) := by
  simp only [complex_phase, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem exists_coordinate_projection :
    ∃ Q : matrix_parameter_space (Fin h) ⧸ prime_matrix_lattice (Fin h) ≃+ (I →
    matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g)),
    ∀ (a : matrix_parameter_space (Fin h)) i, Q a i = (translated_frame_estimate_of_separation ε i a : matrix_parameter_space (Fin g)) := by
  let φ : matrix_parameter_space (Fin h) →+ (I → matrix_parameter_space (Fin g) ⧸ prime_matrix_lattice (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (translated_frame_estimate_of_separation ε i a : matrix_parameter_space (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := exists_frame_of_coordinates ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : prime_matrix_lattice (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [frame_nondegenerate_iff ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem period_function_prod_1 {F : I → period_coordinate_space (Fin g) → ℂ} (hF : ∀ i,
    period_function_condition_1 (Ω i) (prime_matrix_lattice _) q (F i)) :
    period_function_condition_1 (assembled_period_matrix ε Ω) (prime_matrix_lattice _) q fun x => ∏ i, F i (translated_frame_estimate_of_separation ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : period_coordinate_space (Fin h)) (i : I) :
      (fun k => period_vector (assembled_period_matrix ε Ω) a (ε.symm (k, i))) = period_vector (Ω i)
        (translated_frame_estimate_of_separation ε i a) :=
    congrArg (· + complexify_vector_1 (translated_frame_estimate_of_separation ε i a).2) (reindex_block_diagonal_mul_vec ε Ω
      (complexify_vector_1 a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, dot_product_eq_sum_blocks ε (complexify_vector_1 a.1), Finset.mul_sum, complex_phase_sum_1,
      Finset.prod_mul_distrib]
    rfl
  · simp only [stable_of_integral_pairing, real_pairing_eq_sum ε, Complex.ofReal_sum, Finset.mul_sum,
      complex_phase_sum_1, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((frame_nondegenerate_iff ε l).1 hl i))
      (translated_frame_estimate_of_separation ε i a)

omit [DecidableEq I] in
theorem product_translated_frames_ne_zero {F : I → period_coordinate_space (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : period_coordinate_space (Fin h) => ∏ i, F i (translated_frame_estimate_of_separation ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := exists_frame_of_coordinates ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

def field_degree_condition_1 (g d t : ℕ) : Prop :=
  ∀ (K : faltings_data) [NumberField K] (A : AbelianVariety_2 K), Module.finrank ℚ K ≤ d →
  faltings_bound A ≤ g → {P : integral_realization_type A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : faltings_model_data A | IsOfFinAddOrder P ∧ ∀ s : faltings_field_data K, s • P = P}.encard ≤ t

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem encard_le_mul_of_lattice_scaling (X : ComplexTorusAction g k Γ) (c₀ : c ≠ 0)
    {S T : Set (matrix_parameter_space (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have weighted_coordinate_set : ∀ y : matrix_parameter_space (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : paired_residue_indices (Fin g) (c * k),
    y = (k • matrix_parameter_of_residues b : matrix_parameter_space (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ :=
      mem_matrix_lattice_iff_1.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) :=
      ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (mem_matrix_lattice_iff_1.2 ⟨(fun i => l.1 i / (c * k : ℕ),
      fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (matrix_parameter_space (Fin g) ⧸ X.lattice) × paired_residue_indices (Fin g) (c * k)) :
    matrix_parameter_space (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • matrix_parameter_of_residues x.2 : matrix_parameter_space (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy =>
    ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := weighted_coordinate_set (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y,
        rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

def ten_variable_degree_induction (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1),
    x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem comparison_of_bijective_action (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) :
    x.2 ≤ ((ten_variable_degree_induction c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (ten_variable_degree_induction c B G x))

private theorem computable_iterated_degree_bound_2 {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((ten_variable_degree_induction c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := IntegerArithmetic_1.computable_fst_1 .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) :=
    hc.comp (IntegerArithmetic_1.computable_pointwise_add_2 .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) :=
    hB.comp (IntegerArithmetic_1.computable_pointwise_add_2 .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 :=
    IntegerArithmetic_1.computable_pointwise_pow (IntegerArithmetic_1.computable_mul_3 a k) .fst
  IntegerArithmetic_1.computable_snd (IntegerArithmetic_1.computable_iterate_1 (h := ten_variable_degree_induction c B)
    ((IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 k k) a).pair
      (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_snd .snd)
      (IntegerArithmetic_1.computable_pointwise_add_2 (IntegerArithmetic_1.computable_pointwise_add_2 b
      (IntegerArithmetic_1.computable_mul_3 p p)) (.const 1)))) .succ (.const _))

theorem period_action_multiple_bound (restrict : number_field_condition_27) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : ComplexTorusAction g k ⊤), g + k ≤ t → X.nor_100.encard ≤ B t ∨
      ∃ p, X.LinearPeriodAction p (c t) ∧ ∀ y ∈ X.nor_100, ∃ a, c t • y = (p a : matrix_parameter_space (Fin g)))
    (G j a : ℕ) (X : ComplexTorusAction g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.nor_100.encard ≤ ((ten_variable_degree_induction c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (comparison_of_bijective_action c B G j
        (ten_variable_degree_induction c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (ten_variable_degree_induction c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((encard_le_mul_of_lattice_scaling X (c₀ (G + k)) (T := {y ∈ X.nor_100 | ∃ a,
      y = (p a : matrix_parameter_space (Fin g))})
      fun y hy => ⟨fun σ => by
        rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.nor_100.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

theorem torsion_encard_le_fixed_torsion {K : faltings_data} (A : AbelianVariety_2 K) :
    {P : integral_realization_type A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : faltings_model_data A | IsOfFinAddOrder P ∧ ∀ s : faltings_field_data K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := integral_realization_type.map_abelian_variety_points A (algebraMap K base_field) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s =>
      integral_realization_type.ext ?_⟩) fun P _ Q _ e => integral_realization_type.ext ?_
  · change spec_map (s.1 : base_field →+* base_field) ≫ spec_map (algebraMap K base_field) ≫ P.point_morphism =
      spec_map (algebraMap K base_field) ≫ P.point_morphism
    rw [← Category.assoc, spec_map, spec_map, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      base_field_automorphism_comp_algebra_map]
  · have : Flat (spec_map (algebraMap K base_field)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (spec_map (algebraMap K base_field)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (spec_map (algebraMap K base_field))
    exact (cancel_epi (spec_map (algebraMap K base_field))).1 (congrArg integral_realization_type.point_morphism e)

theorem exists_index_of_card_bound (start : fixed_torsion_bound_by_torus_action) (induced : torus_action_transfer_to_top) (zero : reduction_elimination_condition)
    (restrict : number_field_condition_27) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : ComplexTorusAction g k ⊤), g + k ≤ t → X.valuation_subrings_agree_at (r t) → X.nor_100.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d,
      field_degree_condition_1 g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : ComplexTorusAction g 1 ⊤), g ≤ G → X.nor_100.encard ≤ T G := by
    refine ⟨_, fun hc => computable_iterated_degree_bound_2 (c := fun t => (H (t + r t)).factorial)
      (IntegerArithmetic_1.computable_factorial_2 (hH.comp (IntegerArithmetic_1.computable_pointwise_add_2 .id hc.1)))
        hc.2, fun G g X hg => ?_⟩
    refine le_trans (by
      simp) (period_action_multiple_bound restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by
      omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (IntegerArithmetic_1.computable_mul_3 (IntegerArithmetic_1.computable_mul_3 (.const 8) .fst)
      (hD.comp (IntegerArithmetic_1.computable_pointwise_add_2 .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(torsion_encard_le_fixed_torsion A).trans k, k⟩

end NumberFieldEmbeddings_1

end
