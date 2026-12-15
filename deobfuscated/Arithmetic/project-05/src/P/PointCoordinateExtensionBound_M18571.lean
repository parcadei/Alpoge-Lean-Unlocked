module
public import P.RowDependenceOrExistsInvertibleMinor_M94473
public import P.DerivationEqZeroOfMemBot_M19427

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open NumberField Height Module MvPolynomial AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

private theorem det_sum_mul_eq {K : Type} [Field K] [CharZero K] {p m d : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K)
    (b b' : Basis (Fin d) K (Derivation ℚ K K)) (J : Fin d → Fin p) :
    (Matrix.of fun i t => ∑ l, V (J i) l * b' t (z l)).det =
      (Matrix.of fun i t => ∑ l, V (J i) l * b t (z l)).det * (b.toMatrix b').det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i t
  have h : ∀ x, b' t x = ∑ u, b.toMatrix b' u t * b u x := by
    intro x
    conv_lhs => rw [← b.sum_toMatrix_smul_self b' t]
    rw [integer_integrality_condition_2.finite_derivation_apply]
    simp [smul_eq_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun l _ => by ring

private theorem basis_change_det_ne_zero {K M : Type} [Field K] [AddCommGroup M] [Module K M] {d : ℕ}
    (b b' : Basis (Fin d) K M) : (b.toMatrix b').det ≠ 0 := by
  have h := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip b')
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem point_coordinate_extension_bound (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ)
    (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_1 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (h_loc_21743 : ∀ D, derivation_coordinate_condition_1 w D → D = 0)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (eva_108 : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => theta_coordinate_products θ lam y t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => theta_coordinate_products θ lam y t))
      (theta_coordinate_products θ lam y i)) {d : ℕ}
    (aev_100 : Basis (Fin d) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (j₀ : Fin N) :
    ∃ J : Fin (d + 1) → Fin d → Fin p, row_100 S θ lam y hθ n o j₀ aev_100 (J 0) ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin d =>
        row_100 S θ lam y hθ n o j₀ aev_100 (J s.succ) / row_100 S θ lam y hθ n o j₀ aev_100 (J 0) := by
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hE : ∀ e : S.E, IsAlgebraic ℚ (algebraMap S.E C e) := fun e =>
    (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let V : Fin p → Fin (S.r + 1) → gen (theta_coordinate_products θ lam y) := coeff S θ lam y hθ n o j₀
  let z : Fin (S.r + 1) → gen (theta_coordinate_products θ lam y) := exi_109 S θ lam y j₀
  have form_nonneg_of_mem : (n j₀ : C) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
  have h_loc_7434 : ∀ D : Derivation S.E C C, w D = fun i => ∑ l, (V i l : C) * D (z l : C) := by
    intro D
    funext i
    have h := (hy j₀).2.2.2 D i
    rw [nsmul_eq_mul] at h
    have h2 : w D i = (n j₀ : C)⁻¹ * ∑ b, lam (i, b) • S.ω.value_1 b (o j₀) (fun l => y (j₀, l)) D := by
      rw [h, inv_mul_cancel_left₀ form_nonneg_of_mem]
    rw [h2]
    simp only [HomogeneousCoefficientSystem.value_1, Algebra.smul_def, Finset.mul_sum, V, z, coeff, chart_coordinate_entry, exi_109, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have nonvanishing_on_closed_ball_of_frequently : ∀ (D D' : Derivation S.E C C) i, D (w D' i) - D' (w D i) = w ⁅D, D'⁆ i := by
    intro D D' i
    have wed_100 : ∀ X : Derivation S.E C C,
        (n j₀ : C) * w X i = ∑ b, lam (i, b) • S.ω.value_1 b (o j₀) (fun l => y (j₀, l)) X := fun X => by
      rw [← nsmul_eq_mul]; exact ((hy j₀).2.2.2 X i).symm
    have hc : ∀ b, D (S.ω.value_1 b (o j₀) (fun l => y (j₀, l)) D') - D' (S.ω.value_1 b (o j₀) (fun l => y (j₀, l)) D) =
        S.ω.value_1 b (o j₀) (fun l => y (j₀, l)) (⁅D, D'⁆ : Derivation S.E C C) := by
      intro b
      have h_loc_24996 : (⇑(⁅D.restrictScalars S.k, D'.restrictScalars S.k⁆ : Derivation S.k C C) : C → C) = ⇑(⁅D, D'⁆ : Derivation S.E C C) :=
        funext fun a => by simp [Derivation.commutator_apply]
      have h := S.closed C (o j₀) (fun l => y (j₀, l)) (hy j₀).2.2.1 b (D.restrictScalars S.k)
        (D'.restrictScalars S.k)
      rw [h_loc_24996] at h
      exact h
    have hmul : ∀ (X : Derivation S.E C C) (c : C), X ((n j₀ : C) * c) = (n j₀ : C) * X c := fun X c => by
      simp [Derivation.leibniz, Derivation.map_natCast, smul_eq_mul]
    refine mul_left_cancel₀ form_nonneg_of_mem ?_
    rw [mul_sub, ← hmul, ← hmul, wed_100, wed_100, wed_100, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.map_smul, Derivation.map_smul, ← smul_sub, hc]
  have h_loc_1410 : ∀ D, w D = 0 → derivation_coordinate_condition_1 w D := fun D hD u => ⟨⁅D, u⁆, funext fun i => by
    have h := nonvanishing_on_closed_ball_of_frequently D u i
    rw [hD] at h
    simpa using h⟩
  have hinj : ∀ D : Derivation S.E C C, (fun i => ∑ l, (V i l : C) * D (z l : C)) = 0 → D = 0 :=
    fun D h => h_loc_21743 D (h_loc_1410 D (by rw [h_loc_7434]; exact h))
  have h_loc_20155 : ∀ D, derivation_coordinate_condition_1 (fun (D : Derivation S.E C C) i => ∑ l, (V i l : C) * D (z l : C)) D → D = 0 :=
    fun D h => h_loc_21743 D (by rw [funext h_loc_7434]; exact h)
  have h_exists_87 : ∃ D : Derivation S.E C C, D ≠ 0 := by
    obtain ⟨t₀, ht₀⟩ := eva_108
    let x : gen (theta_coordinate_products θ lam y) := ⟨theta_coordinate_products θ lam y t₀, IntermediateField.subset_adjoin _ _ ⟨t₀, rfl⟩⟩
    have trace_bound_of_entry_bounds : Transcendental ℚ (theta_coordinate_products θ lam y t₀) := hind.transcendental ⟨t₀, ht₀⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y)), δ x ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : IsAlgebraic (⊥ : IntermediateField ℚ (gen (theta_coordinate_products θ lam y))) x :=
        GeneratedCotangent_1.is_algebraic_of_derivations_vanish ⊥ fun D _ => h D
      haveI : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ (gen (theta_coordinate_products θ lam y))) :=
        Algebra.IsAlgebraic.of_finite ℚ _
      exact trace_bound_of_entry_bounds ((h1.restrictScalars ℚ).algHom (gen (theta_coordinate_products θ lam y)).val)
    obtain ⟨Δ, hΔ⟩ := integer_integrality_condition_2.exists_absolute_value_extension (gen (theta_coordinate_products θ lam y)) hE δ
    refine ⟨Δ, fun h0 => hδ (Subtype.ext ?_)⟩
    have h := hΔ x
    rw [h0] at h
    simpa using h.symm
  have hfg : ∃ (m : ℕ) (ξ : Fin m → gen (theta_coordinate_products θ lam y)), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, adjoin_generators_eq_top (theta_coordinate_products θ lam y)⟩
  obtain ⟨h_ne_188, h_arg_798, h_arg_10016⟩ :=
    integer_integrality_condition_2.derivation_descent_fg (gen (theta_coordinate_products θ lam y)) hfg hE V z h_exists_87 hinj h_loc_20155
  have hK : (⊤ : IntermediateField ℚ (gen (theta_coordinate_products θ lam y))).FG :=
    ⟨Finset.univ.image (exists_embedding_tensor_retraction (theta_coordinate_products θ lam y)), by simpa using adjoin_generators_eq_top (theta_coordinate_products θ lam y)⟩
  obtain ⟨d', valuation_preserves_integrality_and_smallness, J, -, h_loc_16021, h_loc_11055⟩ := integer_integrality_condition_2.derivation_injectivity_criterion hK V z h_ne_188 h_arg_798 h_arg_10016
  have hd : d' = d := by
    have h1 := Module.finrank_eq_card_basis aev_100
    have h2 := Module.finrank_eq_card_basis valuation_preserves_integrality_and_smallness
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hd
  have hP := basis_change_det_ne_zero aev_100 valuation_preserves_integrality_and_smallness
  have hm : ∀ s, (Matrix.of fun i t => ∑ l, V (J s i) l * valuation_preserves_integrality_and_smallness t (z l)).det =
      row_100 S θ lam y hθ n o j₀ aev_100 (J s) * (aev_100.toMatrix valuation_preserves_integrality_and_smallness).det :=
    fun s => det_sum_mul_eq V z aev_100 valuation_preserves_integrality_and_smallness (J s)
  refine ⟨J, fun h => h_loc_16021 (by rw [hm, h, zero_mul]), ?_⟩
  have h_loc_24996 : (fun s : Fin _ => row_100 S θ lam y hθ n o j₀ aev_100 (J s.succ) / row_100 S θ lam y hθ n o j₀ aev_100 (J 0)) =
      fun s => (Matrix.of fun i t => ∑ l, V (J s.succ i) l * valuation_preserves_integrality_and_smallness t (z l)).det /
        (Matrix.of fun i t => ∑ l, V (J 0 i) l * valuation_preserves_integrality_and_smallness t (z l)).det := by
    funext s
    rw [hm, hm, mul_div_mul_right _ _ hP]
  rw [h_loc_24996]
  exact h_loc_11055

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
