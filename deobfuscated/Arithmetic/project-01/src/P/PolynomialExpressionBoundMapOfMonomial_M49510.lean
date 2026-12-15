import P.ExistsFiniteFiberOffExceptionalSet_M43545

noncomputable section

open Matrix IntermediateField SmoothHypersurfaces_1 ProjectiveVarieties_1.B

namespace ProjectiveVarieties_1.D.scaled_corrections_mem_valuation_subring

variable {K : Type} [Field K] {p q : ℕ}

theorem value_direct_sum_ge_log_card [CharZero K] {τ : Fin p → K} {u : K} (h : u ∈ adjoin ℚ (Set.range τ)) : ∃ c : Fin p → K,
    (∀ a, c a ∈ adjoin ℚ (Set.range τ)) ∧ ∀ (L : Type) [Field L] [CharZero L] (f : K →+* L) (D : Derivation ℚ L L),
      D (f u) = ∑ a, f (c a) * D (f (τ a)) := by
  induction h using adjoin_induction with
  | mem x m =>
    obtain ⟨b, rfl⟩ := m
    exact ⟨Pi.single b 1, fun a => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], fun L _ _ f D => by
      simp [Pi.single_apply, apply_ite f]⟩
  | algebraMap x => exact ⟨0, fun _ => zero_mem _, fun L _ _ f D => by simpa using D.map_algebraMap x⟩
  | add x y _ _ s t =>
    obtain ⟨c, c1, c2⟩ := s
    obtain ⟨d, d1, d2⟩ := t
    exact ⟨c + d, fun a => add_mem (c1 a) (d1 a), fun L _ _ f D => by simp [c2, d2, add_mul, Finset.sum_add_distrib]⟩
  | inv x m s =>
    obtain ⟨c, c1, c2⟩ := s
    exact ⟨fun a => -x⁻¹ ^ 2 * c a, fun a => mul_mem (neg_mem (pow_mem (inv_mem m) 2)) (c1 a), fun L _ _ f D => by
      simp [Derivation.leibniz_inv, c2, Finset.mul_sum, mul_assoc]⟩
  | mul x y m m' s t =>
    obtain ⟨c, c1, c2⟩ := s
    obtain ⟨d, d1, d2⟩ := t
    exact ⟨fun a => x * d a + y * c a, fun a => add_mem (mul_mem m (d1 a)) (mul_mem m' (c1 a)), fun L _ _ f D => by
      simp [c2, d2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]⟩

theorem row_100 {M : Matrix (Fin p) (Fin q) K} {N : Matrix (Fin q) (Fin p) K} (h : M * N = 1) : ∃ f, (N.submatrix f id).det ≠ 0 := by
  by_contra n
  have e : M * N = fun i => ∑ j, M i j • N j := by ext i j; simp [mul_apply]
  refine one_ne_zero (det_one.symm.trans ((congrArg det (h.symm.trans e)).trans
    ((detRowAlternating.toMultilinearMap.map_sum fun i j => M i j • N j).trans (Finset.sum_eq_zero fun g _ => ?_))))
  exact (detRowAlternating.toMultilinearMap.map_smul_univ _ _).trans (smul_eq_zero_of_right _ (not_not.1 (not_exists.1 n g)))

theorem exi_138 (O : ValuationSubring K) (N : Matrix (Fin q) (Fin p) K) {g : Fin p → Fin q} (h : (N.submatrix g id).det ≠ 0) :
    ∃ f, (N.submatrix f id).det ≠ 0 ∧ ∀ i k, (N * (N.submatrix f id)⁻¹) i k ∈ O := by
  have : Nonempty (Fin p → Fin q) := ⟨g⟩
  obtain ⟨f, m⟩ := Finite.exists_max fun f : Fin p → Fin q => O.valuation (N.submatrix f id).det
  have n : (N.submatrix f id).det ≠ 0 := fun z => h (by simpa [z] using m g)
  refine ⟨f, n, fun i k => (O.valuation_le_one_iff _).1 ?_⟩
  have e : (N.submatrix f id).det * (N * (N.submatrix f id)⁻¹) i k = (N.submatrix (Function.update f k i) id).det := by
    refine ((congrFun (det_smul_inv_vecMul_eq_cramer_transpose _ (N i) n.isUnit) k).trans (cramer_transpose_apply _ _ k)).trans (congrArg det ?_)
    ext u v
    by_cases c : u = k <;> simp [c]
  have := m (Function.update f k i)
  rwa [← e, map_mul, mul_le_iff_le_one_right (zero_lt_iff.2 ((map_ne_zero _).2 n))] at this

theorem ext {L : Type} [Field L] (j : K →+* L) (O : ValuationSubring K) : ∃ O' : ValuationSubring L, ∀ y, j y ∈ O' ↔ y ∈ O := by
  obtain ⟨A, h, l⟩ := IsLocalRing.exists_factor_valuationRing (j.comp O.subtype)
  refine ⟨A, fun y => ⟨fun m => by_contra fun n => ?_, fun m => h ⟨y, m⟩⟩⟩
  have frame_residual : y ≠ 0 := fun e => n (e ▸ zero_mem O)
  obtain ⟨z, e⟩ := (l.1 ⟨_, (O.mem_or_inv_mem y).resolve_left n⟩ (.of_mul_eq_one ⟨j y, m⟩ (Subtype.ext
    ((map_mul j _ _).symm.trans ((congrArg j (inv_mul_cancel₀ frame_residual)).trans (map_one j)))))).exists_right_inv
  exact n (((inv_mul_eq_one₀ frame_residual).1 (congrArg Subtype.val e)).symm ▸ z.2)

theorem polynomial_expression_bound_map_of_monomials {m : ℕ} (O : ValuationSubring K) (x : K) (π : (Fin m → Fin p) → K) (t : Matrix (Fin p) (Fin p) K)
    (h : ∀ I : Fin m → Fin p, x * sum_bilinear_columns_mul_transpose π (t ∘ I) ∈ O) (W : Matrix (Fin p) (Fin p) K) (w : ∀ a b, W a b ∈ O) (J : Fin m → Fin p) :
    x * sum_bilinear_columns_mul_transpose π (fun s a => (tᵀ * W) a (J s)) ∈ O := by
  have : x * sum_bilinear_columns_mul_transpose π (fun s a => (tᵀ * W) a (J s)) = ∑ I : Fin m → Fin p, (∏ s, W (I s) (J s)) * (x * sum_bilinear_columns_mul_transpose π (t ∘ I)) := by
    simp only [sum_bilinear_columns_mul_transpose, mul_apply, transpose_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib, Function.comp]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact this ▸ sum_mem fun I _ => mul_mem (prod_mem fun _ _ => w _ _) (h I)

theorem exists_prime_le_of_derivative_det_not_mem (adjoin_bound_of_polynomial_relation : valuation_comparison_condition_8) (transform_polynomial_pair : log_derivative_expansion_with_integrality) (E E₀ : Type) [Field E] [CharZero E] [Field E₀] [CharZero E₀] (j : E₀ →+* E) (p m : ℕ)
    (τ : Fin p → E₀) (π : (Fin m → Fin p) → E₀) (ind : AlgebraicIndependent ℚ τ)
    (h : ∀ O : ValuationSubring E, Over ℚ O → valuation_subring_expansion_condition ℚ O Set.univ (j ∘ τ) (j ∘ π)) :
    (∀ I, IsAlgebraic (adjoin ℚ (Set.range τ)) (π I)) ∧ ∀ O : ValuationSubring E₀, Over ℚ O → valuation_subring_expansion_condition ℚ O Set.univ τ π := by
  have bounded_decomposition_of_component_bounds : AlgebraicIndependent ℚ (j ∘ τ) := ind.map' (f := j.toRatAlgHom) j.injective
  obtain ⟨δ, hδ⟩ := (adjoin_bound_of_polynomial_relation ℚ E).2.1 p _ bounded_decomposition_of_component_bounds
  have key : ∀ O : ValuationSubring E₀, Over ℚ O → ∃ (q : ℕ) (u : Fin q → E₀) (N : Matrix (Fin q) (Fin p) E₀) (g : Fin p → Fin q),
      (∀ i, u i ≠ 0 ∧ (∀ a, N i a ∈ adjoin ℚ (Set.range τ)) ∧ ∀ D : Derivation ℚ E₀ E₀, D (u i) / u i = ∑ a, N i a * D (τ a)) ∧
      (N.submatrix g id).det ≠ 0 ∧ ∀ T : Matrix (Fin p) (Fin p) E₀, (∀ i k, (N * T) i k ∈ O) → ∀ i (J : Fin m → Fin p),
        tendsto_of_flat_valuation_transfer τ i * sum_bilinear_columns_mul_transpose π (fun s a => T a (J s)) ∈ O := fun O o => by
    obtain ⟨O', e⟩ := ext j O
    have o' : Over ℚ O' := fun a => j.toRatAlgHom.commutes a ▸ (e _).2 (o a)
    obtain ⟨q, u, Ξ, t, a, b, c⟩ := transform_polynomial_pair E O' p m _ _ False o' bounded_decomposition_of_component_bounds (by simpa using h O' o')
    have : ∀ i, ∃ v ∈ adjoin ℚ (Set.range τ), j v = u i := fun i => by
      have := (a i).2.1
      rw [Set.range_comp] at this
      exact (adjoin_map ℚ _ j.toRatAlgHom).ge this
    choose v v1 v2 using this
    obtain rfl := funext v2
    choose d d1 d2 using fun i => value_direct_sum_ge_log_card (v1 i)
    let N : Matrix (Fin q) (Fin p) E₀ := of fun i a => d i a / v i
    have k : (of t)ᵀ * (of Ξ * N.map j) = 1 := Matrix.ext fun x y => by
      have := b (δ y) x
      simp only [d2, show ∀ a, δ y (j (τ a)) = _ from hδ y, Function.comp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at this
      simp only [mul_apply, transpose_apply, of_apply, map_apply, N, map_div₀, one_apply, ← this, eq_comm]
    obtain ⟨g, hg⟩ := row_100 ((Matrix.mul_assoc _ _ _).trans k)
    refine ⟨q, v, N, g, fun i => ⟨(map_ne_zero j).1 (a i).1, fun x => div_mem (d1 i x) (v1 i), fun D => ?_⟩,
      fun z => hg ((j.map_det (N.submatrix g id)).symm.trans ((congrArg j z).trans (map_zero j))), fun T w i J => (e _).1 ?_⟩
    · rw [show D (v i) = _ from d2 i E₀ (RingHom.id _) D, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => mul_div_right_comm _ _ _
    · have := polynomial_expression_bound_map_of_monomials O' _ _ (of t) (c i) (of Ξ * (N * T).map j) (fun x y => by
        rw [mul_apply]; exact sum_mem fun l _ => mul_mem ((a l).2.2 x).1 ((e _).2 (w l y))) J
      rw [Matrix.map_mul, ← Matrix.mul_assoc (of Ξ), ← Matrix.mul_assoc, k, Matrix.one_mul] at this
      have z : tendsto_of_flat_valuation_transfer (j ∘ τ) i = j (tendsto_of_flat_valuation_transfer τ i) := Fin.cases (map_one j).symm (fun _ => rfl) i
      simpa only [z, sum_bilinear_columns_mul_transpose, map_mul, map_sum, map_prod, Function.comp, map_apply] using this
  refine ⟨fun I => IsIntegral.isAlgebraic ?_, fun O o => ?_⟩
  · refine IsIntegral.map_of_comp_eq (Subring.inclusion (Subring.closure_eq (adjoin ℚ (Set.range τ)).toSubfield.toSubring).le)
      (RingHom.id E₀) rfl (iInf_valuationSubring_superset.le (Subring.mem_iInf.2 fun ⟨O, s⟩ => ?_))
    obtain ⟨q, u, N, g, a, -, c⟩ := key O fun x => s (IntermediateField.algebraMap_mem _ x)
    have := c 1 (fun i k => by rw [Matrix.mul_one]; exact s ((a i).2.1 k)) 0 I
    simpa [SmoothHypersurfaces_1.tendsto_of_flat_valuation_transfer, sum_bilinear_columns_mul_transpose, one_apply, Finset.prod_boole, ← funext_iff] using this
  · obtain ⟨q, u, N, g, a, b, c⟩ := key O o
    obtain ⟨f, f1, f2⟩ := exi_138 O N b
    refine ⟨p, u ∘ f, fun x y => (N.submatrix f id)⁻¹ x y, fun i => ⟨(a _).1, trivial⟩, fun D x => ?_, c _ f2⟩
    have := congrFun (mulVec_mulVec (fun a => D (τ a)) (N.submatrix f id)⁻¹ (N.submatrix f id)) x
    rw [nonsing_inv_mul _ f1.isUnit, one_mulVec] at this
    simp only [Function.comp, (a _).2.2 D]
    exact this.symm

end ProjectiveVarieties_1.D.scaled_corrections_mem_valuation_subring
