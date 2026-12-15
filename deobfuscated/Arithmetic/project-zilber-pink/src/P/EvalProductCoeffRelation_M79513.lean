import P.TangentFinrankEqTrdegOfAdjoinEqTop_M02680
import P.EventualLinearChangeHeightCriterion_M46262

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open MvPolynomial NumberField
open Filter (atTop eventually_all hyperfilter)
variable {ι Z : Type} [Fintype ι] [Fintype Z] {g : ℕ}

def alg_hom_eq_of_separable_pow {F : Type} [CommRing F] (μ : Z → MvPolynomial ι ℤ) (z : Z → F) (x : ι → F) : F := ∑ m, z m * aeval x (μ m)
omit [Fintype ι] in
lemma map_eval_nested_polynomial_2 {F F' : Type} [CommRing F] [CommRing F'] (φ : F →+* F') (μ : Z → MvPolynomial ι ℤ) (z : Z → F) (x : ι → F) :
    φ (alg_hom_eq_of_separable_pow μ z x) = alg_hom_eq_of_separable_pow μ (fun m => φ (z m)) fun b => φ (x b) := by
  simp only [alg_hom_eq_of_separable_pow, map_sum, map_mul]
  exact Finset.sum_congr rfl fun m _ => congrArg _ (polynomial_intertwine_of_linear φ.toIntAlgHom x _).symm
def BoundedCentralizerWitness {k : Type} [Field k] [NumberField k] (f : Option (Fin g) → ι) (μ : ι → Z → MvPolynomial ι ℤ) (z : ι → Z → k) (h t : ℝ)
    (x : ι → k) : Prop := x (f none) = 1 ∧
  (∀ b ∉ Set.range f, alg_hom_eq_of_separable_pow (μ b) (z b) x = 0 ∧ alg_hom_eq_of_separable_pow (fun m => pderiv b (μ b m)) (z b) x ≠ 0) ∧
  Height.logHeight x ≤ h * Module.finrank ℚ k ∧ ∀ W : Option (Fin g) → ι → k, W none = x →
    (∀ l o, W (some l) (f o) = if o = some l then 1 else 0) →
    (∀ l, ∀ b ∉ Set.range f, ∑ b', alg_hom_eq_of_separable_pow (fun m => pderiv b' (μ b m)) (z b) x * W (some l) b' = 0) →
      jacobian_minor_criterion W ≠ 0 ∧ t * Module.finrank ℚ k ≤ Height.logHeight (jacobian_minor_criterion W)
lemma complex_height_eq_normalized_height (h0 : integral_differential_tensor_lattice) {κ : Type} [Fintype κ] {k : Equ_100} [NumberField k] {x : κ → k} (h : x ≠ 0) :
    complex_vector_height (fun i => (x i : ℂ)) = Height.logHeight x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, x, 1, one_ne_zero, h, fun _ => (one_mul _).symm,
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
lemma polynomial_family_chain_rule {k F : Type} [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (μ : Z → MvPolynomial ι ℤ) (z : Z → F)
    (x : ι → F) : D (alg_hom_eq_of_separable_pow μ z x) = ∑ b, alg_hom_eq_of_separable_pow (fun m => pderiv b (μ m)) z x * D (x b) + ∑ m, aeval x (μ m) * D (z m) := by
  simp only [alg_hom_eq_of_separable_pow, map_sum, D.leibniz, smul_eq_mul, derivation_aeval_int, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
lemma differential_submodule_polynomial_criterion {k F : Type} [Field k] [Field F] [Algebra k F] (𝕂 : IntermediateField k F) (N : Submodule 𝕂 F)
    (D : Derivation k F F) {f : Option (Fin g) → ι} {μ : ι → Z → MvPolynomial ι ℤ}
    (hμ : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) (z : ι → Z → 𝕂) (x : ι → 𝕂) (x1 : x (f none) = 1)
    (he : ∀ b ∉ Set.range f, alg_hom_eq_of_separable_pow (μ b) (z b) x = 0 ∧ alg_hom_eq_of_separable_pow (fun m => pderiv b (μ b m)) (z b) x ≠ 0)
    (hz : ∀ b m, D (z b m) ∈ N) (ht : ∀ l, D (x (f (some l))) ∈ N) (b b' : ι) : D ((x b : F) / x b') ∈ N := by
  classical
  have r : ∀ b ∈ Set.range f, D (x b) ∈ N := by
    rintro _ ⟨_ | l, rfl⟩
    · simp [x1]
    · exact ht l
  have all : ∀ b, D (x b) ∈ N := fun b => by
    by_cases hb : b ∈ Set.range f
    · exact r b hb
    have e := polynomial_family_chain_rule D (μ b) (fun m => algebraMap 𝕂 F (z b m)) fun b => algebraMap 𝕂 F (x b)
    simp only [← map_eval_nested_polynomial_2] at e
    rw [(he b hb).1, map_zero, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), add_assoc] at e
    refine (N.smul_mem_iff (he b hb).2).1 ?_
    rw [Algebra.smul_def]
    refine (eq_neg_of_add_eq_zero_left e.symm).symm ▸ neg_mem (add_mem (N.sum_mem fun b' hb' => ?_) (N.sum_mem fun m _ => ?_))
    · by_cases c : b' ∈ Set.range f
      · exact N.smul_mem _ (r b' c)
      · simp [alg_hom_eq_of_separable_pow, hμ b b' c (Finset.ne_of_mem_erase hb')]
    · rw [show aeval (fun b => algebraMap 𝕂 F (x b)) (μ b m) = algebraMap 𝕂 F (aeval x (μ b m)) from
        polynomial_intertwine_of_linear (algebraMap 𝕂 F).toIntAlgHom x _]
      exact N.smul_mem _ (hz b m)
  rw [D.leibniz_div]
  exact N.smul_mem ((x b')⁻¹ ^ 2) (sub_mem (N.smul_mem (x b') (all b)) (N.smul_mem (x b) (all b')))
lemma coordinate_delta_identity {k κ R I : Type} [Field k] [Fintype κ] [DecidableEq κ] [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    (A : Matrix (κ × R ⊕ I) (κ × R ⊕ I) k) (h1 : ∀ p a, A p (.inr a) = if .inr a = p then 1 else 0)
    (h2 : ∀ l i l' i', i' ≠ i → A (.inl (l, i)) (.inl (l', i')) = 0) :
    A.det = ∏ i, (Matrix.of fun l l' => A (.inl (l, i)) (.inl (l', i))).det := by
  have : A = Matrix.fromBlocks (Matrix.blockDiagonal fun i => Matrix.of fun l l' => A (.inl (l, i)) (.inl (l', i))) 0
      A.toBlocks₂₁ 1 := by
    ext (⟨l, i⟩ | a) (⟨l', i'⟩ | a')
    · by_cases c : i = i'
      · subst c; simp
      · simp [Matrix.blockDiagonal_apply, c, h2 l i l' i' (Ne.symm c)]
    · simp [h1]
    · rfl
    · simp [h1, Matrix.one_apply, eq_comm]
  conv_lhs => rw [this]
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_blockDiagonal, Matrix.det_one, mul_one]

section
variable {R : Type} [Fintype R] [DecidableEq R] [DecidableEq ι] [DecidableEq Z] (f : Option (Fin g) → ι)
  (μ : ι → Z → MvPolynomial ι ℤ)
def hermitian_pairing_eq_twice_norm_sq {k : Type} [Field k] (z : ι → Z → k) (x : R → ι → k) : (R × ι × ι) ⊕ (ι × Z) → k :=
  Sum.elim (fun v => x v.1 v.2.1 / x v.1 v.2.2) fun p => z p.1 p.2
def combined_coordinate_index (I : Finset (ι × Z)) (J : R → Fin g → ι) (b : R → ι) : (Fin g × R) ⊕ I → (R × ι × ι) ⊕ (ι × Z) :=
  Sum.map (fun v => (v.2, J v.2 v.1, b v.2)) Subtype.val
structure Loc {k : Type} [Field k] (z : ι → Z → k) (x : R → ι → k) (I : Finset (ι × Z))
    (d : (Fin g × R) ⊕ I → (R × ι × ι) ⊕ (ι × Z) → k) : Prop where
  e1 : ∀ p q, d p (combined_coordinate_index I (fun _ l => f (some l)) (fun _ => f none) q) = if q = p then 1 else 0
  e2 : ∀ l i i' b b', i' ≠ i → d (.inl (l, i)) (.inl (i', b, b')) = 0
  spe_100 : ∀ p i b b', x i b' ^ 2 * d p (.inl (i, b, b')) = d p (.inl (i, b, f none)) * x i b' - x i b * d p (.inl (i, b', f none))
  finite_prime_condition_of_max_valuation_diff : ∀ l i, ∀ b ∉ Set.range f, ∑ b', alg_hom_eq_of_separable_pow (fun j => pderiv b' (μ b j)) (z b) (x i) * d (.inl (l, i)) (.inl (i, b', f none)) = 0
variable {f μ}
lemma dependence_of_maximal_independent {k G : Type} [Field k] [CharZero k] [Field G] [Algebra k G] (𝕂 : IntermediateField k G)
    (hμ : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) (z : ι → Z → 𝕂) (x : R → ι → 𝕂)
    (x1 : ∀ i, x i (f none) = 1)
    (he : ∀ i, ∀ b ∉ Set.range f, alg_hom_eq_of_separable_pow (μ b) (z b) (x i) = 0 ∧ alg_hom_eq_of_separable_pow (fun m => pderiv b (μ b m)) (z b) (x i) ≠ 0)
    (F : Type) [Field F] [Algebra k F] [Algebra F G] [IsScalarTower k F G] (hF : ∀ b m, ∃ y, algebraMap F G y = z b m)
    (hx : AlgebraicIndependent F fun v : Fin g × R => (x v.2 (f (some v.1)) : G)) :
    ∃ (I : Finset (ι × Z)) (δ : (Fin g × R) ⊕ I → Derivation k G G) (d : _ → _ → 𝕂),
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun j => ((hermitian_pairing_eq_twice_norm_sq z x j : 𝕂) : G))) = Fintype.card ((Fin g × R) ⊕ I) ∧
      (∀ p j, δ p (hermitian_pairing_eq_twice_norm_sq z x j : 𝕂) = d p j) ∧ Loc f μ z x I d := by
  obtain ⟨I, hI, joint_relation_ideal⟩ := derivation_submodule_transfer (k := k) fun p : ι × Z => (z p.1 p.2 : G)
  have ind := hI.sumElim_of_tower (by rintro _ ⟨p, rfl⟩; exact hF _ _) hx
  obtain ⟨tt, h_loc_16547⟩ : ∃ tt, tt = combined_coordinate_index (R := R) I (fun _ l => f (some l)) fun _ => f none := ⟨_, rfl⟩
  have d1 : ∀ i b, hermitian_pairing_eq_twice_norm_sq z x (.inl (i, b, f none)) = x i b := fun i b => by simp [hermitian_pairing_eq_twice_norm_sq, x1]
  have t1 : ∀ l i, hermitian_pairing_eq_twice_norm_sq z x (tt (.inl (l, i))) = x i (f (some l)) := fun l i => h_loc_16547 ▸ d1 _ _
  have t2 : ∀ a, hermitian_pairing_eq_twice_norm_sq z x (tt (.inr a)) = z a.1.1 a.1.2 := fun a => h_loc_16547 ▸ rfl
  have bounded_decomposition_of_component_bounds : AlgebraicIndependent k ((fun j => ((hermitian_pairing_eq_twice_norm_sq z x j : 𝕂) : G)) ∘ tt) := by
    convert ind using 1
    ext (v | p)
    exacts [congrArg Subtype.val (t1 _ _), congrArg Subtype.val (t2 _)]
  have pt : ∀ (N : Submodule 𝕂 G) (D : Derivation k G G), (∀ a, D (hermitian_pairing_eq_twice_norm_sq z x (tt (.inr a)) : 𝕂) ∈ N) → (∀ b m, D (z b m) ∈ N) ∧
      ∀ i, (∀ l, D (hermitian_pairing_eq_twice_norm_sq z x (tt (.inl (l, i))) : 𝕂) ∈ N) → ∀ b b', D (hermitian_pairing_eq_twice_norm_sq z x (.inl (i, b, b')) : 𝕂) ∈ N := fun N D h => by
    simp only [t1, t2] at h ⊢
    have hz := joint_relation_ideal 𝕂 N D (fun p => Subtype.prop _) fun p hp => h ⟨p, hp⟩
    exact ⟨fun b m => hz (b, m), fun i hi b b' => differential_submodule_polynomial_criterion 𝕂 N D hμ z (x i) (x1 i) (he i) (fun b j => hz (b, j)) hi b b'⟩
  have all : ∀ (N : Submodule 𝕂 G) (D : Derivation k G G), (∀ a, D (hermitian_pairing_eq_twice_norm_sq z x (tt a) : 𝕂) ∈ N) → ∀ j, D (hermitian_pairing_eq_twice_norm_sq z x j : 𝕂) ∈ N := by
    rintro N D h (⟨i, b, b'⟩ | p)
    exacts [(pt N D fun _ => h _).2 i (fun _ => h _) b b', (pt N D fun _ => h _).1 p.1 p.2]
  choose δ hδ using fun p => is_admissible_matrix.K.exists_derivation_of_algebraic_independence _ _ _ _ bounded_decomposition_of_component_bounds fun q => if q = p then 1 else 0
  have hδ : ∀ p q, δ p (hermitian_pairing_eq_twice_norm_sq z x (tt q) : 𝕂) = if q = p then 1 else 0 := hδ
  choose d hd using fun p j => Submodule.mem_one.1 (all 1 (δ p) (fun q => Submodule.mem_one.2
    ⟨if q = p then 1 else 0, by rw [hδ]; split_ifs <;> simp⟩) j)
  have analytic_action_of_algebraic_data : ∀ l i a, δ (.inl (l, i)) (hermitian_pairing_eq_twice_norm_sq z x (tt (.inr a)) : 𝕂) ∈ (⊥ : Submodule 𝕂 G) := fun l i a => by rw [hδ]; simp
  have inj := (algebraMap 𝕂 G).injective
  refine ⟨I, δ, d, trdeg_le_of_derivation_vanishing _ tt bounded_decomposition_of_component_bounds fun D h j => (Submodule.mem_bot 𝕂).1 (all ⊥ D (fun a => (Submodule.mem_bot 𝕂).2 (h a)) j),
    fun p j => (hd p j).symm, fun p q => inj ?_, fun l i i' b b' ne => inj ?_, fun p i b b' => inj ?_, fun l i b hb => inj ?_⟩
  · rw [hd, ← h_loc_16547, hδ]; split_ifs <;> simp
  · rw [hd, map_zero]
    exact (Submodule.mem_bot 𝕂).1 ((pt ⊥ _ (analytic_action_of_algebraic_data l i)).2 i' (fun l' => by rw [hδ]; simp [ne]) b b')
  · simp only [map_mul, map_sub, map_pow, hd, d1]
    exact derivation_div_eq_sub_mul_log_deriv (δ p) _ _
  · have e := polynomial_family_chain_rule (δ (.inl (l, i))) (μ b) (fun j => algebraMap 𝕂 G (z b j)) fun b => algebraMap 𝕂 G (x i b)
    have z0 : ∀ j, δ (.inl (l, i)) (algebraMap 𝕂 G (z b j)) = 0 := fun j => (Submodule.mem_bot 𝕂).1 ((pt ⊥ _ (analytic_action_of_algebraic_data l i)).1 b j)
    simp only [← map_eval_nested_polynomial_2, (he i b hb).1, map_zero, z0, mul_zero, Finset.sum_const_zero, add_zero] at e
    simp only [map_sum, map_mul, map_zero, hd, d1]
    exact e.symm
lemma Loc.ev {𝒰 : Filter ℕ} {k : ℕ → Type} [∀ m, Field (k m)] {G : Type} [Field G] (φ : (∀ m, k m) →+* G)
    (hφ : ∀ a b, φ a = φ b → ∀ᶠ m in 𝒰, a m = b m) {z : ι → Z → ∀ m, k m} {x : R → ι → ∀ m, k m} {I : Finset (ι × Z)}
    {d : (Fin g × R) ⊕ I → (R × ι × ι) ⊕ (ι × Z) → ∀ m, k m}
    (h : Loc f μ (fun b j => φ (z b j)) (fun i b => φ (x i b)) I fun p j => φ (d p j)) :
    ∀ᶠ m in 𝒰, Loc f μ (fun b j => z b j m) (fun i b => x i b m) I fun p j => d p j m := by
  have decode_assignment := eventually_all.2 fun p => eventually_all.2 fun q => hφ _ (if q = p then 1 else 0)
    ((h.e1 p q).trans (by split_ifs <;> simp))
  have E2 : ∀ᶠ m in 𝒰, ∀ l i i' b b', i' ≠ i → d (.inl (l, i)) (.inl (i', b, b')) m = 0 := by
    simp only [eventually_all]
    exact fun l i i' b b' ne => hφ _ 0 ((h.e2 l i i' b b' ne).trans (map_zero φ).symm)
  have indexed_polynomial_row := eventually_all.2 fun p => eventually_all.2 fun i => eventually_all.2 fun b => eventually_all.2 fun b' =>
    hφ (x i b' ^ 2 * d p (.inl (i, b, b'))) (d p (.inl (i, b, f none)) * x i b' - x i b * d p (.inl (i, b', f none)))
      (by simpa only [map_mul, map_sub, map_pow] using h.spe_100 p i b b')
  have finitary_prime_condition := eventually_all.2 fun l => eventually_all.2 fun i => eventually_all.2 fun b => eventually_all.2 fun hb =>
    hφ (∑ b', alg_hom_eq_of_separable_pow (fun j => pderiv b' (μ b j)) (z b) (x i) * d (.inl (l, i)) (.inl (i, b', f none))) 0
      (by simpa only [map_sum, map_mul, map_zero, map_eval_nested_polynomial_2] using h.finite_prime_condition_of_max_valuation_diff l i b hb)
  filter_upwards [decode_assignment, E2, indexed_polynomial_row, finitary_prime_condition] with m e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
  refine ⟨fun p q => (e1 p q).trans (by split_ifs <;> rfl), e2, spe_100, fun l i b hb => ?_⟩
  have := map_sum (Pi.evalRingHom k m) (fun b' => alg_hom_eq_of_separable_pow (fun j => pderiv b' (μ b j)) (z b) (x i) *
    d (.inl (l, i)) (.inl (i, b', f none))) Finset.univ
  simp only [map_mul, map_eval_nested_polynomial_2] at this
  exact this.symm.trans (finite_prime_condition_of_max_valuation_diff l i b hb)
lemma ultraproduct_field_transfer {𝒰 : Filter ℕ} [𝒰.NeBot] (hU : 𝒰 ≤ atTop) {k : ℕ → Type} [∀ m, Field (k m)] [∀ m, CharZero (k m)] {G : Type}
    [Field G] [CharZero G] (φ : (∀ m, k m) →+* G) (hφ : ∀ a b, φ a = φ b ↔ ∀ᶠ m in 𝒰, a m = b m) (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹)
    (hμ : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) (z : ι → Z → ∀ m, k m) (P : ∀ m, (ι → k m) → Prop)
    (hP : ∀ m x, P m x → x (f none) = 1 ∧ ∀ b ∉ Set.range f, alg_hom_eq_of_separable_pow (μ b) (fun j => z b j m) x = 0 ∧
      alg_hom_eq_of_separable_pow (fun m => pderiv b (μ b m)) (fun j => z b j m) x ≠ 0)
    (hd : ∀ m (Q : MvPolynomial (Fin g) (k m)), Q ≠ 0 → Q.totalDegree ≤ m → ∃ x, P m x ∧ eval (fun l => x (f (some l))) Q ≠ 0) :
    ∃ (x : R → ι → ∀ m, k m) (I : Finset (ι × Z)) (δ : (Fin g × R) ⊕ I → Derivation (⊥ : Subfield G) G G) (d : _ → _ → ∀ m, k m),
      (∀ m i, P m fun b => x i b m) ∧ Algebra.trdeg (⊥ : Subfield G) (IntermediateField.adjoin (⊥ : Subfield G) (Set.range
        fun j => φ fun m => hermitian_pairing_eq_twice_norm_sq (fun b j => z b j m) (fun i b => x i b m) j)) = Fintype.card ((Fin g × R) ⊕ I) ∧
      (∀ p j, δ p (φ fun m => hermitian_pairing_eq_twice_norm_sq (fun b j => z b j m) (fun i b => x i b m) j) = φ (d p j)) ∧
      ∀ᶠ m in 𝒰, Loc f μ (fun b j => z b j m) (fun i b => x i b m) I fun p j => d p j m := by
  obtain ⟨K, hK⟩ : ∃ K : Subfield G, ∀ a, a ∈ K ↔ ∃ b, φ b = a :=
    ⟨{ φ.range with inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, hi a⟩ }, fun _ => Iff.rfl⟩
  obtain ⟨F, _, constraint_indicator_product, joint_observable_filtration⟩ : ∃ (F : Subfield G) (_ : Countable F), F ≤ K ∧ ∀ b j, φ (z b j) ∈ F :=
    ⟨Subfield.closure (Set.range fun p : ι × Z => φ (z p.1 p.2)), Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.finite_range _).countable.le_aleph0 le_rfl)),
      Subfield.closure_le.2 (by rintro _ ⟨p, rfl⟩; exact (hK _).2 ⟨_, rfl⟩), fun b j => Subfield.subset_closure ⟨(b, j), rfl⟩⟩
  obtain ⟨x, hx⟩ := tangent_finrank_eq_trdeg_of_adjoin_eq_top hU φ hφ (Y := fun m => R → {x // P m x}) (fun m x (v : Fin g × R) => (x v.2).1 (f (some v.1)))
    (fun m => exists_nonzero_eval_of_degree_bound (fun (x : {x // P m x}) l => x.1 (f (some l))) m fun Q p0 d =>
      (hd m Q p0 d).elim fun x a => ⟨⟨x, a.1⟩, a.2⟩) F fun a h => (hK a).1 (constraint_indicator_product h)
  obtain ⟨indexed_univariate_polynomial, gp, hx⟩ : ∃ indexed_univariate_polynomial : R → ι → ∀ m, k m, (∀ m i, P m fun b => indexed_univariate_polynomial i b m) ∧
      AlgebraicIndependent F fun v : Fin g × R => φ (indexed_univariate_polynomial v.2 (f (some v.1))) := ⟨fun i b m => (x m i).1 b, fun m i => (x m i).2, hx⟩
  letI : Algebra (⊥ : Subfield G) F := (Subfield.inclusion bot_le).toAlgebra
  have : IsScalarTower (⊥ : Subfield G) F G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨𝕂, ψ, psi_middle_block, psi_right_coordinate⟩ : ∃ (𝕂 : IntermediateField (⊥ : Subfield G) G) (ψ : (∀ m, k m) →+* 𝕂),
      (∀ a, (ψ a : G) = φ a) ∧ Function.Surjective ψ := ⟨Subfield.extendScalars (bot_le (a := K)),
    φ.codRestrict _ fun a => (hK _).2 ⟨a, rfl⟩, fun _ => rfl, fun y => ((hK _).1 y.2).imp fun _ e => Subtype.ext e⟩
  have hψ : ∀ a b, ψ a = ψ b → ∀ᶠ m in 𝒰, a m = b m := fun a b e => (hφ _ _).1 (by rw [← psi_middle_block, ← psi_middle_block, e])
  have ev : ∀ (ν : Z → MvPolynomial ι ℤ) b i m, alg_hom_eq_of_separable_pow ν (z b) (indexed_univariate_polynomial i) m = alg_hom_eq_of_separable_pow ν (fun j => z b j m) fun b => indexed_univariate_polynomial i b m :=
    fun ν b i m => map_eval_nested_polynomial_2 (Pi.evalRingHom k m) ν _ _
  obtain ⟨I, δ, d, total_degree_aeval_le_sq, hδ, L⟩ := dependence_of_maximal_independent 𝕂 hμ (fun b j => ψ (z b j)) (fun i b => ψ (indexed_univariate_polynomial i b))
    (fun i => by rw [show indexed_univariate_polynomial i (f none) = 1 from _root_.funext fun m => (hP _ _ (gp m i)).1, map_one]) (fun i b hb => ⟨by
      rw [← map_eval_nested_polynomial_2 ψ, show alg_hom_eq_of_separable_pow (μ b) (z b) (indexed_univariate_polynomial i) = 0 from _root_.funext fun m =>
        (ev _ b i m).trans ((hP _ _ (gp m i)).2 b hb).1, map_zero], fun c => by
      rw [← map_eval_nested_polynomial_2 ψ] at c
      obtain ⟨m, hm⟩ := (hψ _ 0 (c.trans (map_zero ψ).symm)).exists
      exact ((hP _ _ (gp m i)).2 b hb).2 ((ev _ b i m).symm.trans hm)⟩) F (fun b j => ⟨⟨_, joint_observable_filtration b j⟩, (psi_middle_block _).symm⟩)
    (by simpa only [psi_middle_block] using hx)
  choose h_loc_4391 h_mem_1699 using fun p j => psi_right_coordinate (d p j)
  obtain rfl : d = fun p j => ψ (h_loc_4391 p j) := by ext1 p; ext1 j; exact (h_mem_1699 p j).symm
  have commute_ad : ∀ j, ((hermitian_pairing_eq_twice_norm_sq (fun b j => ψ (z b j)) (fun i b => ψ (indexed_univariate_polynomial i b)) j : 𝕂) : G) =
      φ fun m => hermitian_pairing_eq_twice_norm_sq (fun b j => z b j m) (fun i b => indexed_univariate_polynomial i b m) j := by
    rintro (⟨i, b, b'⟩ | p)
    · show (ψ (indexed_univariate_polynomial i b) : G) / ψ (indexed_univariate_polynomial i b') = φ (indexed_univariate_polynomial i b / indexed_univariate_polynomial i b')
      rw [psi_middle_block, psi_middle_block, div_eq_mul_inv, ← hi, ← map_mul, ← div_eq_mul_inv]
    · exact psi_middle_block _
  rw [_root_.funext commute_ad] at total_degree_aeval_le_sq
  exact ⟨indexed_univariate_polynomial, I, δ, h_loc_4391, gp, total_degree_aeval_le_sq, fun p j => by rw [← commute_ad, hδ, psi_middle_block], L.ev ψ hψ⟩
def trace_ad_mul_ad_eq_dot_product (g : ℕ) (ι R I : Type) : R ⊕ R ⊕ I → Type := Sum.elim (fun _ => Option (Fin g) → ι) (Sum.elim (fun _ => ι) fun _ => Fin 2)
instance fintype_matrix_fiber {I : Type} : ∀ b, Fintype (trace_ad_mul_ad_eq_dot_product g ι R I b) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option (Fin g) → ι)))
  (Sum.rec (fun _ => inferInstanceAs (Fintype ι)) fun _ => inferInstanceAs (Fintype (Fin 2)))
variable {k : Type} [Field k] {z : ι → Z → k} {x : R → ι → k} {I : Finset (ι × Z)}
  {d : (Fin g × R) ⊕ I → (R × ι × ι) ⊕ (ι × Z) → k}
variable (f z x d) in
def integer_constraint_entry : ∀ b, trace_ad_mul_ad_eq_dot_product g ι R I b → k := Sum.rec (fun i => jacobian_minor_criterion fun o b => o.elim (x i b) fun l => d (.inl (l, i)) (.inl (i, b, f none)))
  (Sum.rec x fun p => ![z p.1.1 p.1.2, 1])
def eval_product_coeff_relation (g : ℕ) {R I : Type} : R ⊕ R ⊕ I → ℤ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => -(g + 1)) fun _ => -2)
lemma Loc.low [NumberField k] (L : Loc f μ z x I d) {h t a : ℝ} (gp : ∀ i, BoundedCentralizerWitness f μ z h t (x i))
    (hz : ∀ b j, Height.logHeight₁ (z b j) / Module.finrank ℚ k ≤ a) : (∀ b, integer_constraint_entry f z x d b ≠ 0) ∧
      Fintype.card R * t + (Fintype.card R * (-((g : ℝ) + 1) * h) + Fintype.card I * (-2 * a)) ≤
        ∑ b, eval_product_coeff_relation g b * (Height.logHeight (integer_constraint_entry f z x d b) / Module.finrank ℚ k) := by
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have E : ∀ i, integer_constraint_entry f z x d (.inl i) ≠ 0 ∧ t * Module.finrank ℚ k ≤ Height.logHeight (integer_constraint_entry f z x d (.inl i)) := fun i => by
    refine (gp i).2.2.2 (fun o b => o.elim (x i b) fun l => d (.inl (l, i)) (.inl (i, b, f none))) rfl ?_ fun l => L.finite_prime_condition_of_max_valuation_diff l i
    rintro l (_ | l')
    · simpa [(gp i).1] using L.spe_100 (.inl (l, i)) i (f none) (f none)
    · simpa [combined_coordinate_index] using L.e1 (.inl (l, i)) (.inl (l', i))
  constructor
  · rintro (i | i | p)
    exacts [(E i).1, fun c => one_ne_zero ((gp i).1.symm.trans (congrFun c (f none))), fun c => one_ne_zero (congrFun c (1 : Fin 2))]
  simp only [eval_product_coeff_relation, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  push_cast
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun p _ => ?_))
  · rw [one_mul, le_div_iff₀ d0]; exact (E i).2
  · exact mul_le_mul_of_nonpos_left ((div_le_iff₀ d0).2 (gp i).2.2.1) (neg_nonpos.2 (by positivity))
  · have := hz p.1.1 p.1.2
    rw [Height.logHeight₁_eq_logHeight] at this
    exact mul_le_mul_of_nonpos_left this (by norm_num)
lemma Loc.up (L : Loc f μ z x I d) (frame_residual : ∀ b, integer_constraint_entry f z x d b ≠ 0) (v : AbsoluteValue k ℝ) {s : ℝ} (s0 : 0 ≤ s)
    (wed_100 : ∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) {ρ : ℕ} (e : Fin ρ ≃ (Fin g × R) ⊕ I) : ∃ I' : Fin ρ → _,
      (Matrix.of fun i j => d (e i) (I' j)).det ≠ 0 ∧ ∑ b, eval_product_coeff_relation g b * Real.log (⨆ i, v (integer_constraint_entry f z x d b i)) ≤
        Real.log (v (Matrix.of fun i j => d (e i) (I' j)).det) - ∑ j, 2 * Real.posLog (v (hermitian_pairing_eq_twice_norm_sq z x (I' j))) +
          (Fintype.card R * (g + 1) : ℕ) * s := by
  choose b₀ J l1 exists_square_decomposition_of_quartic exi_119 using fun i => absolute_value_bound_of_coordinate_relations v s0 wed_100 (fun o b => o.elim (x i b) fun l => d (.inl (l, i)) (.inl (i, b, f none)))
    (fun l b b' => d (.inl (l, i)) (.inl (i, b, b'))) (fun l => L.spe_100 _ i) (frame_residual (.inr (.inl i))) (frame_residual (.inl i))
  have de : (Matrix.of fun i j => d (e i) (combined_coordinate_index I J b₀ (e j))).det =
      ∏ i, (Matrix.of fun l l' => d (.inl (l, i)) (.inl (i, J i l', b₀ i))).det :=
    (Matrix.det_submatrix_equiv_self e (Matrix.of fun p q => d p (combined_coordinate_index I J b₀ q))).trans
      (coordinate_delta_identity _ (fun p a => L.e1 p (.inr a)) fun l i l' i' ne => L.e2 l i i' _ _ ne)
  refine ⟨fun j => combined_coordinate_index I J b₀ (e j), de ▸ Finset.prod_ne_zero_iff.2 fun i _ => l1 i, ?_⟩
  rw [de, map_prod, Real.log_prod fun i _ => v.ne_zero (l1 i), e.sum_comp fun q => 2 * Real.posLog (v (hermitian_pairing_eq_twice_norm_sq z x (combined_coordinate_index I J b₀ q)))]
  simp only [eval_product_coeff_relation, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have map_zeta_ratio_inv_action : ∀ q : Fin g × R, Real.posLog (v (hermitian_pairing_eq_twice_norm_sq z x (combined_coordinate_index I J b₀ (.inl q)))) = 0 := fun q =>
    (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (exists_square_decomposition_of_quartic q.2 _))
  have determinant_product_equations_of_fintype : ∀ p : I, Real.log (⨆ i, v (integer_constraint_entry f z x d (.inr (.inr p)) i)) = Real.posLog (v (hermitian_pairing_eq_twice_norm_sq z x (combined_coordinate_index I J b₀ (.inr p)))) := fun p => by
    rw [Real.posLog_eq_log_max_one (v.nonneg _)]
    refine congrArg _ (le_antisymm (ciSup_le (ι := Fin 2) (Fin.forall_fin_two.2 ⟨le_max_right _ _, v.map_one.trans_le
      (le_max_left _ _)⟩)) (max_le (v.map_one.symm.trans_le ?_) ?_))
    exacts [Finite.le_ciSup (fun i => v (integer_constraint_entry f z x d (.inr (.inr p)) i)) (1 : Fin 2),
      Finite.le_ciSup (fun i => v (integer_constraint_entry f z x d (.inr (.inr p)) i)) (0 : Fin 2)]
  have unit_equation_ratio_height_le : ∑ i, (Real.log (⨆ j, v (integer_constraint_entry f z x d (.inl i) j)) - (g + 1) * Real.log (⨆ j, v (integer_constraint_entry f z x d (.inr (.inl i)) j))) ≤ _ :=
    Finset.sum_le_sum fun i _ => exi_119 i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at unit_equation_ratio_height_le
  simp only [map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, ← Finset.mul_sum, Finset.sum_const_zero]
  push_cast
  linarith
end

lemma differential_lattice_polynomial_criterion (h0 : integral_differential_tensor_lattice) (hg : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) (u1 : dedekind_valuation_condition_1) (h_arg_10914 : polynomial_atlas_arithmetic_condition) (S : NumberFieldUltrafilterData) (hU : (S.𝒰 : Filter ℕ) ≤ atTop)
    {f : Option (Fin g) → ι} {μ : ι → Z → MvPolynomial ι ℤ}
    (hμ : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) (z : ι → Z → ∀ m, S.k m) (a : ℝ) (a0 : 0 ≤ a)
    (hz : ∀ b i m, S.ht (z b i) m ≤ a) (t : ℕ → ℝ) (ht : ∀ m, (g + 3 / 2) * S.h m ≤ t m)
    (hd : ∀ m (P : MvPolynomial (Fin g) (S.k m)), P ≠ 0 → P.totalDegree ≤ m →
      ∃ x, @BoundedCentralizerWitness _ _ _ _ _ _ _ (S.exists_extension_matrix_data m) f μ (fun b i => z b i m) (S.h m) (t m) x ∧ eval (fun l => x (f (some l))) P ≠ 0) : False := by
  classical
  have exists_extension_matrix_data := S.exists_extension_matrix_data
  obtain ⟨r, hr⟩ := exists_nat_gt (4 * a * Fintype.card (ι × Z) + 2)
  obtain ⟨indexed_univariate_polynomial, I, δ, h_loc_4391, gp, total_degree_aeval_le_sq, hδ, E⟩ := ultraproduct_field_transfer (R := Fin r) hU S.φ (fun _ _ => S.residue_field_map_factorization_1) S.map_inv_1 hμ z
    (fun m => BoundedCentralizerWitness f μ (fun b i => z b i m) (S.h m) (t m)) (fun _ _ h => ⟨h.1, h.2.1⟩) hd
  have E' := E.mono fun m l => l.low (gp m) fun b j => (div_le_iff₀ (S.pos m)).1 (hz b j m)
  obtain ⟨k₀, -, o, -⟩ := u1 S
  have := h_arg_10914 S ⊥ _ _ (trace_ad_mul_ad_eq_dot_product g ι (Fin r) I) _ 1 (Fintype.card (Fin r) * (g + 1))
    (fun j m => hermitian_pairing_eq_twice_norm_sq (fun b j => z b j m) (fun i b => indexed_univariate_polynomial i b m) j) (fun i => δ ((Fintype.equivFin _).symm i))
    (fun i => h_loc_4391 ((Fintype.equivFin _).symm i)) (fun m => integer_constraint_entry f (fun b j => z b j m) (fun i b => indexed_univariate_polynomial i b m) fun p j => h_loc_4391 p j m)
    (eval_product_coeff_relation g) (fun _ _ => False) 0 (o ▸ bot_le (a := k₀)) ?_ total_degree_aeval_le_sq (fun i j => hδ _ j) (fun m T hT => by
      rw [Finset.eq_empty_of_forall_notMem fun v wed_100 => let ⟨_, c, _⟩ := hT v wed_100; c]; simp) (by simp) ?_ 1 one_pos
  · obtain ⟨m, e1, e2, spe_100⟩ := (this.and E').exists
    simp only [complex_height_eq_normalized_height h0 (e2 _)] at e1
    have := spe_100.trans e1
    have c : (Fintype.card I : ℝ) ≤ Fintype.card (ι × Z) := Nat.cast_le.2 (Fintype.card_subtype_le _)
    have hp := S.pos m
    rw [Fintype.card_fin] at this
    nlinarith [mul_le_mul_of_nonneg_left (ht m) (Nat.cast_nonneg (α := ℝ) r), mul_lt_mul_of_pos_right hr hp,
      mul_le_mul_of_nonneg_right c (mul_nonneg a0 hp.le)]
  · rintro (⟨i, b, b'⟩ | p)
    · refine ⟨_, 1, rfl, .of_forall fun m => ?_⟩
      rw [NumberFieldUltrafilterData.ht, div_le_one (S.pos m), div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)]
      exact ((hg _ (S.k m) ι fun b => indexed_univariate_polynomial i b m).2.1 b b').trans (gp m i).2.2.1
    · exact ⟨_, a, rfl, .of_forall (hz p.1 p.2)⟩
  filter_upwards [E, E'] with m l e
  refine ⟨e.1, fun v s s0 wed_100 => ?_⟩
  obtain ⟨I', ist_101, ite_101⟩ := l.up e.1 v s0 wed_100 (Fintype.equivFin _).symm
  exact ⟨I', fun _ => false, ist_101, fun j c => by simp at c, by rw [Nat.cast_one, one_mul]; exact ite_101⟩

def height_bound_of_nonvanishing_witnesses : Prop := ∀ (ι Z : Type) [Fintype ι] [Fintype Z] (g : ℕ) (f : Option (Fin g) → ι) (μ : ι → Z → MvPolynomial ι ℤ) (a : ℝ),
  0 ≤ a → (∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) → ∃ n : ℕ, ∀ (k : Equ_100) [NumberField k] (z : ι → Z → k)
    (h c : ℝ), 0 ≤ c → (∀ b i, Height.logHeight₁ (z b i) ≤ a * (h + 1) * Module.finrank ℚ k) →
    (∀ P : MvPolynomial (Fin g) k, P ≠ 0 → P.totalDegree ≤ n →
      ∃ x, BoundedCentralizerWitness f μ z h ((g + 2) * h - c) x ∧ eval (fun l => x (f (some l))) P ≠ 0) → h ≤ (n + 2) * (field_height_constant k + Module.finrank ℚ k + c)
lemma field_height_constant_nonneg_1 (k : Equ_100) [NumberField k] : 0 ≤ field_height_constant k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
theorem number_field_polynomial_of_valuation (h0 : integral_differential_tensor_lattice) (hg : SiegelGeometry.weighted_degree_sequence_condition.theta_field_condition) (u1 : dedekind_valuation_condition_1) (h_arg_10914 : polynomial_atlas_arithmetic_condition) : height_bound_of_nonvanishing_witnesses := by
  intro ι Z _ _ g f μ a a0 hμ
  by_contra! H
  choose k exists_extension_matrix_data z h c c0 hz hd lt using H
  have d1 : ∀ m, (1 : ℝ) ≤ Module.finrank ℚ (k m) := fun m => Nat.one_le_cast.2 Module.finrank_pos
  have analytic_at_of_local_condition := fun m => field_height_constant_nonneg_1 (k m)
  have key : ∀ m : ℕ, 2 + 2 * c m ≤ h m ∧ (m + 1) * (field_height_constant (k m) + Module.finrank ℚ (k m)) ≤ h m := fun m => by
    have := lt m
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (c0 m)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (add_nonneg (analytic_at_of_local_condition m) (zero_le_one.trans (d1 m)))
    constructor <;> nlinarith [d1 m, analytic_at_of_local_condition m, c0 m]
  have pos : ∀ m, 0 < h m := fun m => by linarith [(key m).1, c0 m]
  refine differential_lattice_polynomial_criterion h0 hg u1 h_arg_10914 ⟨hyperfilter ℕ, k, exists_extension_matrix_data, h, pos, squeeze_zero (fun m => div_nonneg (by linarith [d1 m, analytic_at_of_local_condition m]) (pos m).le)
    (fun m => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)⟩ Nat.hyperfilter_le_atTop hμ
    (fun b i m => z m b i) (2 * a) (by linarith) (fun b i m => ?_) _ (fun m => ?_) hd
  · rw [div_le_div_iff₀ (pos m) (by positivity)]; linarith [(key m).2]
  · refine (div_le_iff₀ (pos m)).2 ((div_le_iff₀ (by linarith [d1 m])).2 ((hz m b i).trans
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    nlinarith [(key m).1, c0 m]
  · show (g + 3 / 2) * h m ≤ _
    linarith [(key m).1]
end is_admissible_matrix.galois_equivariant_correspondence_growth
