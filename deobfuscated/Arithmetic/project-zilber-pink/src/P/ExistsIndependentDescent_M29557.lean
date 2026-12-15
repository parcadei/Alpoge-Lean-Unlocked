import P.PowMulMemOfSpanMulLe_M64728
import P.ExtensionOfMatrixHypotheses_M49578
import P.SiegelZilberPinkHeightBound_M91952

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.Top.U
open Matrix Module Complex finite_scale_index.L finite_scale_index.Lie

theorem exists_independent_descent (H : ∀ L : Subfield ℂ, Countable L → ∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y)
    {E' E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (le : E' ≤ E) {n : ℕ} (hn : n * finrank ℚ E' ≤ finrank ℚ E)
    {T : Type} [Zero T] (f : Fin n → T) : ∃ t : (ℂ ≃+* ℂ) → T, (∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') ∧
      ∀ (σ : ℂ ≃+* ℂ) k, ∃ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ' a = σ a) ∧ t σ' = f k := by
  classical
  have : FiniteDimensional ℚ E' := .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have : NumberField E := ⟨⟩
  have : NumberField E' := ⟨⟩
  have : Nonempty (E' →+* ℂ) := ⟨E'.val.toRingHom⟩
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := n)
    (fun x : E →+* ℂ => x.comp (IntermediateField.inclusion le).toRingHom)
    (by rwa [NumberField.Embeddings.card, NumberField.Embeddings.card, mul_comm])
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin n).trans_le (hy.trans_eq (Fintype.card_coe _).symm))
  choose τ hτ using fun k => H E.toSubfield (finBasis ℚ E).equivFun.injective.countable (x k).1
  obtain ⟨τ₀, h₀⟩ := H E'.toSubfield (finBasis ℚ E').equivFun.injective.countable y
  let R' : (ℂ ≃+* ℂ) → E' → ℂ := fun σ a => σ a
  let s : (E' → ℂ) → Fin n → ℂ ≃+* ℂ := fun u k => ((τ k).trans τ₀.symm).trans (Function.invFun R' u)
  refine ⟨fun σ => Function.extend (fun k (a : E) => s (R' σ) k a) f 0 fun a : E => σ a, fun σ σ' h => ?_, fun σ k => ?_⟩
  · simp only [show R' σ = R' σ' from funext fun a => h a (le a.2), show (fun a : E => σ a) = _ from funext fun a => h a a.2]
  · have e : R' (s (R' σ) k) = R' σ := funext fun a => by
      have : τ k a = τ₀ a := (hτ k ⟨a, le a.2⟩).trans ((RingHom.congr_fun (Finset.mem_filter.1 (x k).2).2 a).trans (h₀ a).symm)
      simp only [R', s, RingEquiv.trans_apply, this, RingEquiv.symm_apply_apply]
      exact congrFun (Function.invFun_eq (f := R') ⟨σ, rfl⟩) a
    refine ⟨s (R' σ) k, fun a h => congrFun e ⟨a, h⟩, ?_⟩
    simp only [e]
    refine Function.Injective.extend_apply (fun k k' h => x.injective (Subtype.ext (RingHom.ext fun a => ?_))) _ _ k
    exact (hτ k a).symm.trans ((τ₀.symm.injective (RingEquiv.injective _ (congrFun h a))).trans (hτ k' a))
theorem injective_rat_mul_vec_of_full_rank {n m : ℕ} {φ : Matrix (Fin n) (Fin m) ℤ} (h : φ.rank = m) :
    Function.Injective (φ.map (Int.cast : ℤ → ℚ)).mulVec := by
  have a := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← Matrix.rank, h, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at a
  have b : LinearIndependent ℤ φ.col := mulVec_injective_iff.1 (LinearMap.ker_eq_bot.1 a)
  have c := (linearIndependent_algebraMap_comp_iff (S := ℚ)).2 b
  rw [mulVec_injective_iff]
  exact c

variable {n m r : ℕ} {L : IntegralLieBracket n} {L' : IntegralLieBracket m} {J : complex_coordinate_condition n ℝ} {E E' : BoundedLieFiltration} {A : Matrix (Fin r) (Fin r) ℤ} {μ ν ξ : Fin r → ℤ}
theorem rational_matrix_condition_of_tagged_preservation {φ : Matrix (Fin n) (Fin m) ℤ} (h : TaggedMatrixPreservation L L' φ) : rectangular_matrix_condition L' L (φ.map (Int.cast : ℤ → ℚ)) := fun x => by
  have a : ∀ {k : ℕ} (M : IntegralLieBracket k) (v : complex_coordinate_condition k ℤ), (ad M ℤ v).map (Int.castRingHom ℚ) = ad M ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v) := fun M v =>
    Matrix.ext fun i j => by
      simp only [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_id, eq_intCast, Int.cast_sum,
        Int.cast_mul]
  have t : ∀ i, φ.map (Int.cast : ℤ → ℚ) * ad L' ℚ (Pi.single i 1) =
      ad L ℚ (φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → ℚ) := fun i => by
    have := congrArg (fun M => M.map (Int.castRingHom ℚ)) (h.2 (Pi.single i 1))
    simp only [Matrix.map_mul, a] at this
    rwa [show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply],
      show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (φ *ᵥ Pi.single i 1) = φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1 from funext fun j => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]] at this
  rw [pi_eq_sum_univ' x]
  simp only [ad_sum_1, ad_smul_of_comm_ring, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, t]
theorem graph_coordinates_eq_rational_trace (φ : Matrix (Fin n) (Fin m) ℤ) : graph_coordinates φ = exists_positive_trace_ratio (φ.map (Int.cast : ℤ → ℚ)) := Matrix.ext fun _ _ => by simp [graph_coordinates, exists_positive_trace_ratio]

theorem complex_parameter_refl : complex_parameter_condition_1 A μ μ := ⟨0, .z, by simp⟩
theorem lie_constraints_neg (h : complex_parameter_condition_1 A μ ν) : complex_parameter_condition_1 A (-μ) (-ν) := by
  obtain ⟨v, h, rfl⟩ := h
  refine ⟨-v, ?_, by rw [mulVec_neg]; abel⟩
  induction h with
  | z => exact neg_zero (G := Fin r → ℤ).symm ▸ .z
  | s v i _ a =>
    convert WeightReflectionOrbit.s _ i a using 1
    rw [neg_add, ← Pi.single_neg, neg_vecMul]
    congr 2
    simp only [Pi.sub_apply, Pi.neg_apply]; ring
theorem parameter_condition_trans (h : complex_parameter_condition_1 A μ ν) (h' : complex_parameter_condition_1 A ν ξ) : complex_parameter_condition_1 A μ ξ := by
  obtain ⟨v, h, rfl⟩ := h
  obtain ⟨w, h', rfl⟩ := h'
  refine ⟨v + w, ?_, by rw [mulVec_add]; abel⟩
  induction h' with
  | z => rwa [add_zero]
  | s w i _ a =>
    convert WeightReflectionOrbit.s _ i a using 1
    rw [add_assoc, add_vecMul, vecMul_transpose A v, sub_sub]
theorem box {U} (P : ComplexVectorPairData L J E A U) (a : J ∈ homogeneous_system_of_integral_extension L) (σ) : P.μ σ ∈ Set.Icc (-1 : Fin r → ℤ) 1 := by
  have : ∀ i, -1 ≤ P.μ σ i ∧ P.μ σ i ≤ 1 := fun i => by
    have e : ad L ℂ (block_mem_lie_algebra_iff J) *ᵥ _ = _ := P.con_105 σ i
    have c := congrArg (· *ᵥ (σ ∘ P.e i)) (ad_cube_eq_neg a)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, e, mulVec_smul, smul_smul, ← neg_smul] at c
    have h := smul_left_injective ℂ (ModularBranchData.eval_ne_zero_iff_eventually P σ i) c
    generalize P.μ σ i = a at h
    have : ((a * (a - 1) * (a + 1) : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination I * h - (a : ℂ) ^ 3 * (I ^ 2 - 1) * I_sq - a * I_sq
    have := Int.cast_eq_zero.1 this
    simp only [mul_eq_zero] at this
    omega
  exact ⟨fun i => (this i).1, fun i => (this i).2⟩
theorem embedding_weights_of_nonreal_conjugates (mv : valuation_subring_extension_condition) (P : ComplexVectorPairData L J E A ⊤) (j : J ∈ homogeneous_system_of_integral_extension L) (cm : complex_matrix_function_condition E) (F : P.Full_1) {a : ℂ} (ha : a ∈ E)
    (a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0) (t : (ℂ ≃+* ℂ) → Fin r → ℤ) (ht : ∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') :
    ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ P' : ComplexVectorPairData L J' E A ⊤, P'.Full_1 ∧ ∀ σ, complex_parameter_condition_1 A (P.μ σ) (P'.μ σ) ∧
      (0 < (σ a).im → complex_parameter_condition_1 A (P.μ σ) (t σ) → P'.μ σ = t σ) := by
  classical
  let w := fun σ => if complex_parameter_condition_1 A (P.μ σ) (t σ) then t σ else P.μ σ
  have tez_100 : ∀ σ, complex_parameter_condition_1 A (P.μ σ) (w σ) := fun σ => by
    simp only [w]; split_ifs with h
    exacts [h, complex_parameter_refl]
  have c := fun σ => ModularBranchData.conj P σ (σ.trans starRingAut) fun _ _ => rfl
  have twm_100 : ∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E, σ a = σ' a) → w σ = w σ' := fun σ σ' h => by
    simp only [w, ht σ σ' h, neg_inj.1 ((c σ).symm.trans (ModularBranchData.conj P σ' _ fun a b => congrArg star (h a b)))]
  have q : ∀ σ, complex_parameter_condition_1 A (P.μ σ) (if 0 < (σ a).im then w σ else -w (σ.trans starRingAut)) := fun σ => by
    split_ifs
    · exact tez_100 σ
    · have := lie_constraints_neg (tez_100 (σ.trans starRingAut))
      rwa [c, neg_neg] at this
  obtain ⟨J', b, P', f, e⟩ := mv _ L J j E r A P cm F _ q fun σ σ' h => by
    have i : (σ' a).im = -(σ a).im := by rw [h a ha]; rfl
    by_cases s : 0 < (σ a).im
    · rw [if_pos s, if_neg (by linarith), twm_100 _ σ fun x y => (congrArg star (h x y)).trans (star_star _)]
    · rw [if_neg s, if_pos (by have := lt_of_le_of_ne (not_lt.1 s) (a0 σ); linarith), neg_neg]
      exact twm_100 _ _ h
  exact ⟨J', b, P', f, fun σ => e ▸ ⟨q σ, fun x y => by simp only [w, if_pos x, if_pos y]⟩⟩
theorem exists_uniform_rank_threshold (mv : valuation_subring_extension_condition) (r : ℕ) : ∃ k : ℕ, ∀ {n} {L : IntegralLieBracket n} {J E E'} {A : Matrix (Fin r) (Fin r) ℤ} (P : ComplexVectorPairData L J E A ⊤),
    J ∈ homogeneous_system_of_integral_extension L → complex_matrix_function_condition E' → complex_matrix_function_condition E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E → P.Full_1 →
    (∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') → ∃ J' ∈ prime_quotient_substitution_relations L J, ∃ P' : ComplexVectorPairData L J' E A ⊤, P'.Full_1 ∧
      ∀ σ, complex_parameter_condition_1 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, complex_parameter_condition_1 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, f, -, hf⟩ := (Set.finite_Icc (-1 : Fin r → ℤ) 1).fin_param
  refine ⟨k, fun {n L J E E' A} P j valuation_le_of_map_le cm le hk F h => ?_⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := exists_independent_descent (fun L c => (SiegelGeometry.F.siegel_zilber_pink_height_bound_1 L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := valuation_le_of_map_le.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((valuation_le_of_map_le.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := embedding_weights_of_nonreal_conjugates mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → complex_parameter_condition_1 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := embedding_weights_of_nonreal_conjugates mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf.ge ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', b, P', F', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [ModularBranchData.conj P σ _ fun _ _ => rfl]; exact lie_constraints_neg w)
    exact ⟨σ'.trans starRingAut, by rw [ModularBranchData.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
def vacuum_relations_of_full {D : IsHypersurfacePresentation} (P : ComplexVectorPairData D.L D.y₀ E A ⊤) (cm : complex_matrix_function_condition E) (t : P.Full_1 ∧ Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, P.μ σ ≠ 0) : FermionicVacuumRelations D E :=
  ⟨1, fun _ => r, fun _ => A, fun _ => ⊤, fun _ => P, cm, ⟨iSup_const, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩, fun _ => t⟩
theorem exists_exp_decay (hc : bounded_convex_lie_chart_laws) (ext : exists_full_vector_pair_same_mu) (mv : valuation_subring_extension_condition) (r : ℕ) : ∃ k : ℕ, ∀ {D : IsHypersurfacePresentation} {E E'} {A : Matrix (Fin r) (Fin r) ℤ}
    (P : ComplexVectorPairData D.L D.y₀ E' A ⊤), complex_matrix_function_condition E' → complex_matrix_function_condition E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E →
    ∃ (D' : IsHypersurfacePresentation) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), TaggedMatrixPreservation D'.L D.L φ ∧ AffineLieMorphism D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      CommonFormallyEtaleHypersurfaceChart D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ ∃ P' : ComplexVectorPairData D'.L D'.y₀ E A ⊤, P'.Full_1 ∧
        ∀ σ, complex_parameter_condition_1 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, complex_parameter_condition_1 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, hk⟩ := exists_uniform_rank_threshold mv r
  refine ⟨k, fun {D E E' A} P valuation_le_of_map_le cm le h => ?_⟩
  obtain ⟨n, L, φ, a, b, c, Q, F, e⟩ := ext _ _ _ D.mem _ _ _ P E valuation_le_of_map_le cm le
  obtain ⟨J', x, P', y⟩ := hk Q b valuation_le_of_map_le cm le h F fun σ σ' h => e ▸ neg_inj.1
    ((ModularBranchData.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (ModularBranchData.conj P σ' _ fun a b => congrArg star (h a b)))
  rw [e] at y
  refine ⟨⟨n, L, J', connectedComponentIn_subset _ _ x⟩, φ, a, affine_lie_morphism_of_linear_action hc (rational_matrix_condition_of_tagged_preservation a) (injective_rat_mul_vec_of_full_rank a.1)
    (mem_connectedComponentIn D.mem) (graph_coordinates_eq_rational_trace φ ▸ b) (graph_coordinates_eq_rational_trace φ ▸ x), ⟨range_mul_vec_is_subalgebra (rational_matrix_condition_of_tagged_preservation a), c.trans (Submodule.span_mono ?_)⟩, P', y⟩
  rintro _ ⟨ω, v, s, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem up (hc : bounded_convex_lie_chart_laws) (ext : exists_full_vector_pair_same_mu) (mv : valuation_subring_extension_condition) : SubobjectUltraproduct := by
  rintro D E' ⟨p⟩
  have i : ∀ j, is_lie_invariant D (p.U j) := fun j x y b => by
    refine Submodule.iSup_induction p.U (motive := fun x => ad D.L ℚ x *ᵥ y ∈ p.U j) (p.sum.1.ge trivial) (fun l x a => ?_)
      (by simp [ad_zero_2]) fun x x' a a' => by simpa only [ad_add_3, add_mulVec] using add_mem a a'
    by_cases e : j = l
    · subst e; exact ModularBranchData.fg_adjoin_and_is_transcendence_basis (p.P j) x a y b
    · exact (mem_matrix_centralizer_iff.1 (p.sum.2 j l e b) x a).symm ▸ zero_mem _
  choose W i' c using fun j => (i j).tendsto_of_completion_fixed
  choose F ι π s e _ f _ g using fun j => (i j).exists_limit_polynomial_system (i' j) (c j)
  choose Q q _ using fun j => exists_vector_pair_of_map (J' := (F j).y₀) (U' := ⊤) (p.P j) (s j).proj_comp_smul_add (by rw [← e]; exact matrix_condition_base_change_1 (s j).proj_comp_smul_add _)
    (fun l z => ((p.P j).mem l).1 (by
      rw [← ModularBranchData.exists_base_coordinates_of_galois_stable_line (p.P j) (β := ι j * π j) (fun x a => by rw [← mulVec_mulVec, f j x a]) l, map_rational_matrix_mul_1, ← mulVec_mulVec, z,
        mulVec_zero])) (eq_top_iff.2 fun x _ => ⟨_, g j x, (s j).wei_100 x⟩)
  choose k hk using exists_exp_decay hc ext mv
  refine ⟨∑ j, k (p.r j), fun E cm le h => exists_alg_hom_of_relations cm (fun j => (s j).hom (e j)) (fun j x => ⟨_, (s j).wei_100 x⟩) (fun x a y _ => ?_)
    fun j => ?_⟩
  · have : ⨆ j, p.U j ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := iSup_le fun j u b => by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← f j u b, mulVec_mulVec, (s j).definable_formula_forall_of_reindex, a, ad_zero_2, Matrix.mul_zero, zero_mulVec]
    rw [ad_mul_vec_eq_neg_swap, ad_rat_cast_2, show ad D.L ℚ x = 0 from ext_of_mulVec_single fun l =>
      (LinearMap.mem_ker.1 (this (p.sum.1.ge trivial))).trans (zero_mulVec _).symm, show exists_positive_trace_ratio 0 = 0 from matrix_lift_zero, zero_mulVec, neg_zero]
  · obtain ⟨D', φ, -, a, b, P', x, y⟩ := hk _ (Q j) p.cm cm le (le_trans (Nat.mul_le_mul_right _
      (Finset.single_le_sum (f := fun j => k (p.r j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) h)
    obtain ⟨-, t1, t2, σ, matrix_submodule_bound_combined⟩ := p.prime_power_move_estimate j
    obtain ⟨σ', integral_base_of_positive_level⟩ := (y σ).2 _ complex_parameter_refl
    exact ⟨D', _, a, b, vacuum_relations_of_full P' cm ⟨x, t1, t2, σ', by rwa [integral_base_of_positive_level, q]⟩, fun _ σ ν w => (y σ).2 ν (parameter_condition_trans (y σ).1 w)⟩

theorem transpose_eq_of_symmetric {s : ℕ} {B : Matrix (Fin s) (Fin s) ℤ} (h : Is A B) (b : B.IsSymm) : Aᵀ = A ∧ r = s := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨by simpa [IsSymm] using b.submatrix e, Fin.equiv_iff_eq.1 ⟨e⟩⟩
theorem intermediate_field_absolute_bound : absolute_value_extension_of_ultraproduct := fun hc _ block_perturbation_estimate ext exists_integral_matrix_of_real_roots dec exists_injective_matrix_extension exi_138 _ up D => by
  obtain ⟨m, F, π, a, b⟩ := dec D
  have one : ∀ j, ∃ G α z E, AffineLieMorphism (F j) G α z ∧ Nonempty (FermionicVacuumRelations G E) := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := block_perturbation_estimate _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    obtain ⟨n, L, φ, e1, e2, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
    have complex_block_matrix : J ≠ 0 := fun z => (a j).2.1 (eq_zero_of_basepoint_zero (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := exists_nonzero_weight_of_nonzero_ideal P x' complex_block_matrix
    let G : IsHypersurfacePresentation := ⟨n, L, _, e2⟩
    have l : AffineLieMorphism (F j) G _ 0 := affine_lie_morphism_of_linear_action hc (rational_matrix_condition_of_tagged_preservation e1) (injective_rat_mul_vec_of_full_rank e1.1) x (graph_coordinates_eq_rational_trace φ ▸ e2) (graph_coordinates_eq_rational_trace φ ▸ mem_connectedComponentIn e2)
    have t : Aᵀ = A ∧ 2 ≤ r → ∃ G α z E, AffineLieMorphism (F j) G α z ∧ Nonempty (FermionicVacuumRelations G E) := fun t =>
      ⟨G, _, _, E, l, ⟨vacuum_relations_of_full (D := G) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩⟩
    rcases exists_integral_matrix_of_real_roots r A (Set.range P.μ) P.operator_relations_of_anticommutation.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, s⟩ with h | h | h | h
    · obtain ⟨G', α, z, u, v⟩ := exists_injective_matrix_extension G E r A Q cm f (fun z => s (funext fun i => by
        have := Q.con_105 σ i
        rw [show block_mem_lie_algebra_iff (graph_coordinates φ *ᵥ J) = 0 from funext fun k => ofReal_eq_zero.2 (congrFun z k), exists_integral_commutator_expansion, ad_zero_2, zero_mulVec, e] at this
        simpa using (smul_eq_zero.1 this.symm).resolve_right (ModularBranchData.eval_ne_zero_iff_eventually Q σ i))) (e ▸ h)
      exact ⟨G', _, _, E, affine_lie_morphism_comp l u, v⟩
    · exact t ((transpose_eq_of_symmetric h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
    · exact t ((transpose_eq_of_symmetric h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega)
    · exact t ⟨(transpose_eq_of_symmetric h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  choose G α z E' l p using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := exists_lie_direct_sum_decomposition G
  obtain ⟨γ, -, g⟩ := d.flat_bound_of_surjective_tests (fun j => (a j).2.2.1) b l
  classical
  obtain ⟨r, E, r1, r2, cm, sp, e⟩ := exi_138 (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, q, w⟩ := exists_alg_hom_of_relations cm (fun j => (d.cont_diff_at_smul_fderiv_apply j).hom (d.frame_residual j)) (fun j x => ⟨_, (d.cont_diff_at_smul_fderiv_apply j).wei_100 x⟩) (fun x h y _ => by
    rw [joint_projections_injective d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show cartier_operator_of_perfect_field (0 : complex_coordinate_condition G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  refine ⟨D', _, _, _, affine_lie_morphism_comp g x, ⟨y, E, q, w, r, r1, r2, fun ν n1 power_growth_estimate_of_le_pow f f1 f2 => sp ν n1 power_growth_estimate_of_le_pow f f1 (f2.trans
    (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ))))⟩, fun u _ => ?_⟩
  rw [add_zero, matrix_transform_mul_1, ← mulVec_mulVec, ← mulVec_add, LinearMap.range_eq_map, map_mem_of_generators_mem]
  exact ⟨_, mem_derivation_residue_set_top, rfl⟩
end finite_scale_index.Top.U
