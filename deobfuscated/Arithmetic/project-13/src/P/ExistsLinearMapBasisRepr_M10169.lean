import P.PhasedCoordinateEmpty_M66232

noncomputable section
namespace w_arith.AllDegreesForm_1.IntegralDegreeBounds
open NumberField Module w_arith.AllDegreesForm_1

variable {F : Type} [Field F] [NumberField F]

theorem sum_phased_period_repr {r : ℕ} (s : Fin r → 𝓞 F) (x : Finset (Fin r) → ℝ)
    (hx : ∀ φ : F →+* ℂ, ∑ J, (x J : ℂ) * phased_period_coordinate (fun i => φ (s i)) ∅ J = 0)
    (i : Free.ChooseBasisIndex ℤ (𝓞 F)) :
    ∑ J, ((RingOfIntegers.basis F).repr (phased_period_coordinate s ∅ J) i : ℝ) * x J = 0 := by
  classical
  set ω := RingOfIntegers.basis F
  set bQ := integralBasis F
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, ← Module.finrank_eq_card_basis bQ]
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let E := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hE : E.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ bQ
    have := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e
    rw [h0, zero_pow two_ne_zero] at this
    exact (map_eq_zero _).1 this
  let v : Free.ChooseBasisIndex ℤ (𝓞 F) → ℂ :=
    fun k => ∑ J, ((ω.repr (phased_period_coordinate s ∅ J) k : ℤ) : ℂ) * (x J : ℂ)
  have wed_100 : Matrix.vecMul v E = 0 := by
    funext j
    have hφ := hx ((e j : F →ₐ[ℚ] ℂ) : F →+* ℂ)
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, E, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_symm, v]
    rw [← hφ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    have blo_104 : ((phased_period_coordinate s ∅ J : 𝓞 F) : F) = ∑ k, ((ω.repr (phased_period_coordinate s ∅ J) k : ℤ) : F) * (bQ k) := by
      conv_lhs => rw [← ω.sum_repr (phased_period_coordinate s ∅ J)]
      simp [bQ, integralBasis_apply, zsmul_eq_mul]
      rfl
    have h_loc_4491 : phased_period_coordinate (fun i => (e j : F →ₐ[ℚ] ℂ) (s i : F)) ∅ J =
        (e j : F →ₐ[ℚ] ℂ) ((phased_period_coordinate s ∅ J : 𝓞 F) : F) := by
      simp [phased_coordinate_empty, map_prod]
    simp only [RingHom.coe_coe] at h_loc_4491 ⊢
    rw [h_loc_4491, blo_104, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_intCast, Equiv.refl_symm, Equiv.refl_apply]
    ring
  have height_cons_one_le_sum := Matrix.eq_zero_of_vecMul_eq_zero hE wed_100
  have h_loc_18471 : v i = 0 := congrFun height_cons_one_le_sum i
  have : ((∑ J, ((ω.repr (phased_period_coordinate s ∅ J) i : ℤ) : ℝ) * x J : ℝ) : ℂ) = 0 := by
    rw [← h_loc_18471]; push_cast; rfl
  exact_mod_cast this

theorem exists_linear_map_basis_repr (y : Free.ChooseBasisIndex ℤ (𝓞 F) → ℝ) :
    ∃ Y : F →ₗ[ℚ] ℝ, ∀ x : 𝓞 F, Y (x : F) = ∑ i, y i * ((RingOfIntegers.basis F).repr x i : ℝ) := by
  refine ⟨∑ i, y i • ((Algebra.linearMap ℚ ℝ).comp ((integralBasis F).coord i)), fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Basis.coord_apply, smul_eq_mul,
    RingOfIntegers.coe_eq_algebraMap, integralBasis_repr_apply]
  simp

theorem exists_linear_form_separating_subgroup (I : AddSubgroup (𝓞 F)) (x₀ : 𝓞 F) (hx₀ : x₀ ∉ I) :
    ∃ Y : F →ₗ[ℚ] ℝ, (∀ x ∈ I, ∃ m : ℤ, Y (x : F) = m) ∧ ¬ ∃ m : ℤ, Y (x₀ : F) = m := by
  classical
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x₀ : 𝓞 F ⧸ I)) (mt (QuotientAddGroup.eq_zero_iff x₀).1 hx₀)
  let ψ : 𝓞 F →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' I)
  choose q hq using fun i => QuotientAddGroup.mk_surjective (ψ (RingOfIntegers.basis F i))
  obtain ⟨Y, hY⟩ := exists_linear_map_basis_repr (F := F) (fun i => (q i : ℝ))
  let v : 𝓞 F → ℚ := fun x => ∑ i, q i * ((RingOfIntegers.basis F).repr x i : ℚ)
  have h_loc_2056 : ∀ x : 𝓞 F, Y (x : F) = (v x : ℝ) := fun x => by
    rw [hY]; simp [v]
  have key : ∀ x : 𝓞 F, ψ x = (QuotientAddGroup.mk' _ : ℚ →+ AddCircle (1 : ℚ)) (v x) := by
    intro x
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr x]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← hq i, mul_comm, ← zsmul_eq_mul, map_zsmul]
    rfl
  have hint : ∀ x : 𝓞 F, ψ x = 0 ↔ ∃ m : ℤ, Y (x : F) = m := by
    intro x
    rw [key, h_loc_2056]
    change ((v x : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by rw [← hn]; simp⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (v x : ℝ) = ((m : ℚ) : ℝ) := by rw [hm]; simp
      rw [Rat.cast_injective this]; simp
  refine ⟨Y, fun x hx => (hint x).1 ?_, fun h => hχ ((hint x₀).2 h)⟩
  change χ (QuotientAddGroup.mk' I x) = 0
  rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]

theorem integral_coefficient_estimate_1 {a r : ℕ} (s : Fin r → 𝓞 F) (sc : Fin a → 𝓞 F)
    (e : Fin a ↪ Fin r) (lie_weight_generator : ∀ j, s (e j) = sc j) (c : Fin (finrank ℚ F) → Finset (Fin a) → ℤ)
    (G : ℝ) (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value_1 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (hb' : ∀ i, house (b' i) * G ≤ 4) (h_loc_4196 C rational_matrix_bound Λ : ℝ) (h_loc_477 : 0 < h_loc_4196) (hC : 0 ≤ C)
    (h_loc_13571 : ∀ J, house ((phased_period_coordinate s ∅ J : 𝓞 F) : F) ≤ rational_matrix_bound)
    (h_loc_9143 : ∀ (Y : F →ₗ[ℚ] ℝ) (ξ : Finset (Fin r) → ℤ) (η : ℝ), 0 ≤ η → η ≤ h_loc_4196 →
      (∀ J, |(ξ J : ℝ) - Y ((phased_period_coordinate s ∅ J : 𝓞 F) : F)| ≤ η) →
      ∃ h : F, integral_family_condition (id : 𝓞 F → 𝓞 F) h ∧
        ∀ x : F, |Y x - (Algebra.trace ℚ F (h * x) : ℝ)| ≤ η * C * house x)
    (h_loc_18716 : h_loc_4196 * (1 + C * rational_matrix_bound) < 1) (hKC : number_field_specialization_condition)
    (h_le_4055 : ((2 : ℝ) ^ r) ^ 2 / h_loc_4196 ≤ Real.exp Λ) (h_le_861 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ) :
    BoundedIntegralLifts s Λ := by
  classical
  set ω := RingOfIntegers.basis F with hω
  have h_loc_10914 : ∀ (c : Finset (Fin r) → ℤ) i,
      ω.repr (value_1 s c) i = ∑ J, c J * ω.repr (phased_period_coordinate s ∅ J) i := by
    intro c i
    simp only [value_1, phased_coordinate_empty, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  have house_zero_2 : ∀ c : Finset (Fin r) → ℤ, (∀ i, ∑ J, c J * ω.repr (phased_period_coordinate s ∅ J) i = 0) →
      value_1 s c = 0 := by
    intro c h
    refine (LinearEquiv.map_eq_zero_iff ω.repr).1 (Finsupp.ext fun i => ?_)
    rw [h_loc_10914, h i, Finsupp.coe_zero, Pi.zero_apply]
  have h_loc_23536 : ∀ (h : F) (c : Finset (Fin r) → ℤ), Algebra.trace ℚ F (h * ((value_1 s c : 𝓞 F) : F)) =
      ∑ J, (c J : ℚ) * Algebra.trace ℚ F (h * (phased_period_coordinate s ∅ J : 𝓞 F)) := by
    intro h c
    rw [coe_period_linear_combination, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, trace_int_cast_mul]
  let lie_adjoint_matrix : Finset (Fin r) ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq (by simp)
  let eι := Fintype.equivFin (Free.ChooseBasisIndex ℤ (𝓞 F))
  let M : Matrix (Fin (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F)))) (Fin (2 ^ r)) ℤ :=
    Matrix.of fun i j => ω.repr (phased_period_coordinate s ∅ (lie_adjoint_matrix.symm j)) (eι.symm i)
  have hmul : ∀ k : Fin (2 ^ r) → ℤ, M.mulVec k = 0 → value_1 s (k ∘ lie_adjoint_matrix) = 0 := by
    intro k hk
    refine house_zero_2 _ fun i => ?_
    have h1 := congrFun hk (eι i)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Equiv.symm_apply_apply,
      Pi.zero_apply] at h1
    rw [← h1, ← Equiv.sum_comp lie_adjoint_matrix]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp [mul_comm]
  have hK := hKC (Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 F))) (2 ^ r) M h_loc_4196 h_loc_477 (by
    intro ξ y h_arg_11728 k hk
    obtain ⟨Y, hY⟩ := exists_linear_map_basis_repr (fun i => y (eι i))
    have h_loc_828 : ∀ J, Y ((phased_period_coordinate s ∅ J : 𝓞 F) : F) = ∑ i', y i' * (M i' (lie_adjoint_matrix J) : ℝ) := by
      intro J
      rw [hY, ← Equiv.sum_comp eι]
      simp [M, hω]
    obtain ⟨h, h_le_466, h_le_5879⟩ := h_loc_9143 Y (ξ ∘ lie_adjoint_matrix) h_loc_4196 h_loc_477.le le_rfl (fun J => by
      rw [h_loc_828]; exact h_arg_11728 (lie_adjoint_matrix J))
    choose m hm using fun J => h_le_466 (phased_period_coordinate s ∅ J)
    have heq : ∀ J, ξ (lie_adjoint_matrix J) = m J := by
      intro J
      have h1 := h_le_5879 ((phased_period_coordinate s ∅ J : 𝓞 F) : F)
      have h2 : |(ξ (lie_adjoint_matrix J) : ℝ) - Y ((phased_period_coordinate s ∅ J : 𝓞 F) : F)| ≤ h_loc_4196 := by
        rw [h_loc_828]; exact h_arg_11728 (lie_adjoint_matrix J)
      have h3 : ((Algebra.trace ℚ F (h * ((phased_period_coordinate s ∅ J : 𝓞 F) : F)) : ℚ) : ℝ) = (m J : ℝ) := by
        have := hm J; simp only [id] at this; rw [this]; simp
      rw [h3] at h1
      have h4 : h_loc_4196 * C * house ((phased_period_coordinate s ∅ J : 𝓞 F) : F) ≤ h_loc_4196 * C * rational_matrix_bound :=
        mul_le_mul_of_nonneg_left (h_loc_13571 J) (by positivity)
      have h5 : |((ξ (lie_adjoint_matrix J) - m J : ℤ) : ℝ)| < 1 := by
        push_cast
        calc |(ξ (lie_adjoint_matrix J) : ℝ) - m J|
            = |((ξ (lie_adjoint_matrix J) : ℝ) - Y ((phased_period_coordinate s ∅ J : 𝓞 F) : F)) +
                (Y ((phased_period_coordinate s ∅ J : 𝓞 F) : F) - m J)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < 1 := by nlinarith
      have abv_100 : |ξ (lie_adjoint_matrix J) - m J| < 1 := by exact_mod_cast h5
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 abv_100)
    have wed_100 := hmul k hk
    have ht := h_loc_23536 h (k ∘ lie_adjoint_matrix)
    rw [wed_100] at ht
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h0, mul_zero, map_zero] at ht
    have h7 : ((∑ J, m J * (k ∘ lie_adjoint_matrix) J : ℤ) : ℚ) = 0 := by
      push_cast
      rw [ht]
      refine Finset.sum_congr rfl fun J _ => ?_
      have := hm J; simp only [id] at this; rw [this]; ring
    have h_loc_9582 : ∑ J, m J * (k ∘ lie_adjoint_matrix) J = 0 := by exact_mod_cast h7
    rw [dotProduct, ← Equiv.sum_comp lie_adjoint_matrix, ← h_loc_9582]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [heq]; rfl)
  have h_loc_19040 : ∀ x : Finset (Fin r) → ℝ, (∀ φ : F →+* ℂ,
      ∑ J, (x J : ℂ) * phased_period_coordinate (fun i => φ (s i)) ∅ J = 0) →
      ∃ c, value_1 s c = 0 ∧ ∀ J, |x J - c J| ≤ Real.exp Λ := by
    intro x hx
    obtain ⟨k, matrix_comparison_of_local_data, entry_bound_and_exists_pullback⟩ := hK (x ∘ lie_adjoint_matrix.symm) (fun i => by
      have h1 := sum_phased_period_repr s x hx (eι.symm i)
      rw [← h1, ← Equiv.sum_comp lie_adjoint_matrix]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp [M, mul_comm, hω])
    refine ⟨k ∘ lie_adjoint_matrix, hmul k matrix_comparison_of_local_data, fun J => ?_⟩
    have h1 := entry_bound_and_exists_pullback (lie_adjoint_matrix J)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
    refine h1.trans (le_trans ?_ h_le_4055)
    push_cast
    rfl
  have hvadd : ∀ c c' : Finset (Fin r) → ℤ, value_1 s (c + c') = value_1 s c + value_1 s c' := by
    intro c c'
    simp [value_1, add_mul, Finset.sum_add_distrib]
  have h_loc_462 : ∀ x : 𝓞 F, ∃ c, value_1 s c = x := by
    let V : (Finset (Fin r) → ℤ) →+ 𝓞 F :=
      { toFun := fun c => value_1 s c
        map_zero' := by simp [value_1]
        map_add' := hvadd }
    intro x₀
    by_contra hno
    have hx₀ : x₀ ∉ V.range := fun ⟨c, hc⟩ => hno ⟨c, hc⟩
    obtain ⟨Y, h_arg_8314, h_loc_2708⟩ := exists_linear_form_separating_subgroup V.range x₀ hx₀
    have hmono : ∀ J, phased_period_coordinate s ∅ J ∈ V.range := fun J => ⟨Pi.single J 1, by
      simp [V, value_1, Pi.single_apply]⟩
    choose ξ hξ using fun J => h_arg_8314 _ (hmono J)
    obtain ⟨h, h_le_466, h_le_5879⟩ := h_loc_9143 Y ξ 0 le_rfl h_loc_477.le (fun J => by rw [hξ J]; simp)
    obtain ⟨m, hm⟩ := h_le_466 x₀
    refine h_loc_2708 ⟨m, ?_⟩
    have h1 := h_le_5879 (x₀ : F)
    rw [zero_mul, zero_mul] at h1
    have h2 := abs_nonpos_iff.1 h1
    simp only [id] at hm
    rw [hm] at h2
    push_cast at h2
    linarith
  refine ⟨fun x => ?_, h_loc_19040⟩
  let q : Fin (finrank ℚ F) → ℝ := fun i => ((Algebra.trace ℚ F (b' i * x) : ℚ) : ℝ)
  let P : Fin (finrank ℚ F) → Finset (Fin r) → ℝ :=
    fun i J => ∑ J', if J'.map e = J then (c i J' : ℝ) else 0
  let X : Finset (Fin r) → ℝ := fun J => ∑ i, q i * P i J
  have hPc : ∀ i J, ((P i J : ℝ) : ℂ) = ∑ J', if J'.map e = J then (c i J' : ℂ) else 0 := by
    intro i J
    simp only [P]
    push_cast
    refine Finset.sum_congr rfl fun J' _ => ?_
    split_ifs <;> simp
  have h_loc_1950 : ∀ i (w : Finset (Fin r) → ℂ),
      ∑ J, ((P i J : ℝ) : ℂ) * w J = ∑ J', (c i J' : ℂ) * w (J'.map e) := by
    intro i w
    simp_rw [hPc, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq]
  have hle_118 : ∀ i J, |P i J| ≤ 2 * G := by
    intro i J
    by_cases blo_104 : ∃ J' : Finset (Fin a), J'.map e = J
    · obtain ⟨J', rfl⟩ := blo_104
      have : P i (J'.map e) = c i J' := by
        simp only [P]
        rw [Finset.sum_eq_single J']
        · simp
        · intro invariant_pair_approx _ eva_108; simp [Finset.map_inj, eva_108]
        · simp
      rw [this]; exact hc i J'
    · push_neg at blo_104
      have : P i J = 0 := Finset.sum_eq_zero fun J' _ => by simp [blo_104 J']
      rw [this, abs_zero]; linarith
  obtain ⟨c₀, hc₀⟩ := h_loc_462 x
  have h_loc_4491 : ∀ (φ : F →+* ℂ) J, phased_period_coordinate (fun i => φ (s i)) ∅ J = φ ((phased_period_coordinate s ∅ J : 𝓞 F) : F) := by
    intro φ J; simp [phased_coordinate_empty, map_prod]
  have hrel : ∀ φ : F →+* ℂ,
      ∑ J, (((X J - c₀ J : ℝ)) : ℂ) * phased_period_coordinate (fun i => φ (s i)) ∅ J = 0 := by
    intro φ
    simp_rw [h_loc_4491]
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have h1 : ∑ J, (c₀ J : ℂ) * φ ((phased_period_coordinate s ∅ J : 𝓞 F) : F) = φ (x : F) := by
      rw [← hc₀, coe_period_linear_combination, map_sum]; simp
    rw [h1]
    have h2 : ∀ i, ∑ J, (q i : ℂ) * (((P i J : ℝ) : ℂ) * φ ((phased_period_coordinate s ∅ J : 𝓞 F) : F)) =
        (q i : ℂ) * φ ((value_1 sc (c i) : 𝓞 F) : F) := by
      intro i
      rw [← Finset.mul_sum, h_loc_1950 i (fun J => φ ((phased_period_coordinate s ∅ J : 𝓞 F) : F))]
      congr 1
      rw [coe_period_linear_combination, map_sum]
      refine Finset.sum_congr rfl fun J' _ => ?_
      rw [period_coordinate_map_empty s sc e lie_weight_generator]; simp
    have h3 : ∑ J, ((X J : ℝ) : ℂ) * φ ((phased_period_coordinate s ∅ J : 𝓞 F) : F) =
        ∑ i, (q i : ℂ) * φ ((value_1 sc (c i) : 𝓞 F) : F) := by
      simp only [X]
      push_cast
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => h2 i
    rw [h3]
    conv_rhs => rw [trace_dual_basis_expansion hb (x : F)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Rat.smul_def, q]
  obtain ⟨c₁, h_ne_zero_390, hc₁⟩ := h_loc_19040 (fun J => X J - c₀ J) hrel
  refine ⟨c₀ + c₁, by rw [hvadd, hc₀, h_ne_zero_390, add_zero], fun J => ?_⟩
  have hq : ∀ i, |q i| ≤ finrank ℚ F * (4 / G * house (x : F)) := by
    intro i
    have pri_105 : house (b' i) ≤ 4 / G := by rw [le_div_iff₀ hG]; exact hb' i
    refine (abs_trace_le_finrank_mul_height _).trans (mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right pri_105 (house_nonneg _))) (Nat.cast_nonneg _))
  have hX : |X J| ≤ Real.exp Λ * house (x : F) := by
    have hhx := house_nonneg (x : F)
    calc |X J| ≤ ∑ i, |q i * P i J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (finrank ℚ F), finrank ℚ F * (4 / G * house (x : F)) * (2 * G) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hq i) (hle_118 i J) (abs_nonneg _) (by positivity)
      _ = 8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) := by
          simp [Finset.card_univ]; field_simp; ring
      _ ≤ Real.exp Λ * house (x : F) := mul_le_mul_of_nonneg_right h_le_861 hhx
  have h1 := hc₁ J
  simp only [Pi.add_apply, Int.cast_add]
  calc |(c₀ J : ℝ) + c₁ J| = |X J - (X J - c₀ J - c₁ J)| := by ring_nf
    _ ≤ |X J| + |X J - c₀ J - c₁ J| := abs_sub _ _
    _ ≤ Real.exp Λ * house (x : F) + Real.exp Λ := add_le_add hX h1
    _ = Real.exp Λ * (1 + house (x : F)) := by ring

theorem phased_period_union {r : ℕ} (s : Fin r → 𝓞 F) {A B : Finset (Fin r)} (hAB : Disjoint A B) :
    ((phased_period_coordinate s ∅ (A ∪ B) : 𝓞 F) : F) = ((phased_period_coordinate s ∅ A : 𝓞 F) : F) * ((phased_period_coordinate s ∅ B : 𝓞 F) : F) := by
  simp [phased_coordinate_empty, Finset.prod_union hAB]

theorem house_value_le {r : ℕ} (t : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    house ((value_1 t c : 𝓞 F) : F) ≤ ∑ J, |(c J : ℝ)| * house ((phased_period_coordinate t ∅ J : 𝓞 F) : F) := by
  rw [coe_period_linear_combination]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs]

theorem integral_tuple_extension {r a₁ a₃ a₄ : ℕ} (s : Fin r → 𝓞 F)
    (sc : Fin a₁ → 𝓞 F) (e₁ : Fin a₁ ↪ Fin r) (h_loc_12827 : ∀ j, s (e₁ j) = sc j)
    (aeval_mem_span_of_quotient_span : Fin a₃ → 𝓞 F) (e₃ : Fin a₃ ↪ Fin r) (h_loc_13062 : ∀ j, s (e₃ j) = aeval_mem_span_of_quotient_span j)
    (inu_100 : Fin a₄ → 𝓞 F) (e₄ : Fin a₄ ↪ Fin r) (h_loc_3152 : ∀ j, s (e₄ j) = inu_100 j)
    (hdisj : ∀ i j, e₁ i ≠ e₄ j) (c : Fin (finrank ℚ F) → Finset (Fin a₁) → ℤ) (G : ℝ)
    (hG : 0 < G) (hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G) (b' : Fin (finrank ℚ F) → F)
    (hb : ∀ i j, Algebra.trace ℚ F (b' i * ((value_1 sc (c j) : 𝓞 F) : F)) = if i = j then 1 else 0)
    (h_loc_13085 : ∀ i, house ((value_1 sc (c i) : 𝓞 F) : F) ≤ 2 * G)
    (h : F) (hh : integral_family_condition (fun i => value_1 sc (c i)) h) (ξ : Finset (Fin r) → ℤ) (η : ℝ)
    (hξ : ∀ J, |((Algebra.trace ℚ F (h * (phased_period_coordinate s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤ η)
    (a : 𝓞 F) (ε : ℝ) (h_loc_16679 : integral_approximation_condition (id : 𝓞 F → 𝓞 F) ((a : F) * h) ε) (ProductCoordinateModel weighted_degree_sequence_condition SeparatingRingProjections : ℝ)
    (hfin : ∀ x : 𝓞 F, ∃ cf, a ∣ x - value_1 aeval_mem_span_of_quotient_span cf ∧ ∀ J, |(cf J : ℝ)| ≤ ProductCoordinateModel)
    (hHT : ∀ J, house ((phased_period_coordinate aeval_mem_span_of_quotient_span ∅ J : 𝓞 F) : F) ≤ weighted_degree_sequence_condition)
    (hinf : ∀ x : 𝓞 F, ∃ (ci : Fin (finrank ℚ F) → Finset (Fin a₄) → ℤ) (x₁ : 𝓞 F),
      a * x = ∑ i, value_1 inu_100 (ci i) * value_1 sc (c i) + a * x₁ ∧ house (x₁ : F) ≤ SeparatingRingProjections ∧
      ∀ i J, |(ci i J : ℝ)| ≤ SeparatingRingProjections * (1 + house ((a * x : 𝓞 F) : F)))
    (x : 𝓞 F) : ∃ m : ℤ, |((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) - m| ≤
      2 ^ a₃ * ProductCoordinateModel * η + finrank ℚ F * 2 ^ a₄ *
        (SeparatingRingProjections * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * ProductCoordinateModel * weighted_degree_sequence_condition))) * 2 ^ a₁ * (2 * G) * η +
      finrank ℚ F * ε * SeparatingRingProjections := by
  classical
  have hη : 0 ≤ η := (abs_nonneg _).trans (hξ ∅)
  have h_mem_1702 : 0 ≤ SeparatingRingProjections := by
    obtain ⟨_, x₁, _, hx₁, _⟩ := hinf 0
    exact (house_nonneg _).trans hx₁
  have hBf : 0 ≤ ProductCoordinateModel := by
    obtain ⟨cf, _, hcf⟩ := hfin 0
    exact (abs_nonneg _).trans (hcf ∅)
  have h_le_3355 : 0 ≤ weighted_degree_sequence_condition := (house_nonneg _).trans (hHT ∅)
  let q : Fin (finrank ℚ F) → ℚ := fun i => Algebra.trace ℚ F (b' i * (x : F))
  let x' : 𝓞 F := x - ∑ i, ⌊q i⌋ • value_1 sc (c i)
  have h_loc_21770 : ((x' : 𝓞 F) : F) = (x : F) - ∑ i,
      ((⌊q i⌋ : ℤ) : ℚ) • ((value_1 sc (c i) : 𝓞 F) : F) := by
    simp [x', Rat.smul_def]
  have h_loc_22620 : ((x' : 𝓞 F) : F) = ∑ i, (q i - ⌊q i⌋ : ℚ) • ((value_1 sc (c i) : 𝓞 F) : F) := by
    rw [h_loc_21770]
    conv_lhs => enter [1]; rw [trace_dual_basis_expansion hb (x : F)]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have h_loc_20660 : house ((x' : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) := by
    rw [h_loc_22620]
    refine (house_sum_le_sum_house _ _).trans ?_
    calc ∑ i, house ((q i - ⌊q i⌋ : ℚ) • ((value_1 sc (c i) : 𝓞 F) : F))
        ≤ ∑ _i : Fin (finrank ℚ F), 2 * G := by
          refine Finset.sum_le_sum fun i _ => (house_rat_smul_le _ _).trans ?_
          have h0 : (q i - ⌊q i⌋ : ℚ) = Int.fract (q i) := rfl
          have h1 : |((q i - ⌊q i⌋ : ℚ) : ℝ)| ≤ 1 := by
            rw [h0, abs_le]
            constructor
            · have : (0 : ℝ) ≤ ((Int.fract (q i) : ℚ) : ℝ) := Rat.cast_nonneg.2 (Int.fract_nonneg _)
              linarith
            · exact_mod_cast (Int.fract_lt_one (q i)).le
          calc |((q i - ⌊q i⌋ : ℚ) : ℝ)| * house ((value_1 sc (c i) : 𝓞 F) : F) ≤ 1 * (2 * G) :=
                mul_le_mul h1 (h_loc_13085 i) (house_nonneg _) zero_le_one
            _ = 2 * G := one_mul _
      _ = finrank ℚ F * (2 * G) := by simp [Finset.card_univ]
  choose n hn using hh
  have h_loc_16151 : ((Algebra.trace ℚ F (h * x) : ℚ) : ℝ) =
      ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) + ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) := by
    have : (x : F) = (x' : F) + ∑ i, ((⌊q i⌋ : ℤ) : F) * ((value_1 sc (c i) : 𝓞 F) : F) := by
      rw [h_loc_21770]; simp [Rat.smul_def]
    rw [this, mul_add, map_add, Finset.mul_sum, map_sum]
    push_cast
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, trace_int_cast_mul, hn i]
    push_cast; ring
  obtain ⟨cf, ⟨z, hz⟩, hcf⟩ := hfin x'
  obtain ⟨ci, z₁, hz₁, h_arg_6035, hci⟩ := hinf z
  obtain ⟨δ, hδ, h_le_7123⟩ := h_loc_16679
  have h_loc_18591 : house ((value_1 aeval_mem_span_of_quotient_span cf : 𝓞 F) : F) ≤ 2 ^ a₃ * ProductCoordinateModel * weighted_degree_sequence_condition := by
    refine (house_value_le aeval_mem_span_of_quotient_span cf).trans ?_
    calc ∑ J, |(cf J : ℝ)| * house ((phased_period_coordinate aeval_mem_span_of_quotient_span ∅ J : 𝓞 F) : F) ≤ ∑ _J : Finset (Fin a₃), ProductCoordinateModel * weighted_degree_sequence_condition :=
          Finset.sum_le_sum fun J _ => mul_le_mul (hcf J) (hHT J) (house_nonneg _) hBf
      _ = 2 ^ a₃ * ProductCoordinateModel * weighted_degree_sequence_condition := by simp [Finset.card_univ]; ring
  have h_loc_21498 : house ((a * z : 𝓞 F) : F) ≤ finrank ℚ F * (2 * G) + 2 ^ a₃ * ProductCoordinateModel * weighted_degree_sequence_condition := by
    rw [← hz]
    have e1 : ((x' - value_1 aeval_mem_span_of_quotient_span cf : 𝓞 F) : F) =
        (x' : F) + ((-1 : ℤ) : F) * ((value_1 aeval_mem_span_of_quotient_span cf : 𝓞 F) : F) := by
      push_cast; ring
    rw [e1]
    refine (house_add_le _ _).trans (add_le_add h_loc_20660 ?_)
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    simpa using h_loc_18591
  set h_loc_22535 := SeparatingRingProjections * (1 + (finrank ℚ F * (2 * G) + 2 ^ a₃ * ProductCoordinateModel * weighted_degree_sequence_condition)) with h_arg_3027
  have h_loc_18304 : ∀ i J, |(ci i J : ℝ)| ≤ h_loc_22535 := fun i J =>
    (hci i J).trans (mul_le_mul_of_nonneg_left (by linarith) h_mem_1702)
  have h_le_2201 : 0 ≤ h_loc_22535 := (abs_nonneg _).trans (h_loc_18304 ⟨0, Module.finrank_pos⟩ ∅)
  have h_loc_954 : x' = value_1 aeval_mem_span_of_quotient_span cf + (∑ i, value_1 inu_100 (ci i) * value_1 sc (c i) + a * z₁) := by
    rw [← hz₁, ← hz]; ring
  have pol_110 : ((value_1 aeval_mem_span_of_quotient_span cf : 𝓞 F) : F) = ∑ J, (cf J : F) * ((phased_period_coordinate s ∅ (J.map e₃) : 𝓞 F) : F) := by
    rw [coe_period_linear_combination]
    simp_rw [period_coordinate_map_empty s aeval_mem_span_of_quotient_span e₃ h_loc_13062]
  have polynomial_relation_iff : ((∑ i, value_1 inu_100 (ci i) * value_1 sc (c i) : 𝓞 F) : F) =
      ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
        ((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : F) *
            ((phased_period_coordinate s ∅ (k.2.1.map e₄ ∪ k.2.2.map e₁) : 𝓞 F) : F) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sum]
    simp only [map_mul, ← RingOfIntegers.coe_eq_algebraMap, Int.cast_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, coe_period_linear_combination, coe_period_linear_combination, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
    have hd : Disjoint (J.map e₄) (J'.map e₁) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨j, _, rfl⟩ ⟨j', _, hj'⟩
      exact hdisj j' j hj'
    rw [phased_period_union s hd, period_coordinate_map_empty s inu_100 e₄ h_loc_3152, period_coordinate_map_empty s sc e₁ h_loc_12827]
    ring
  obtain ⟨ad_cube_apply_eq_ad_apply, thr_100⟩ := hδ z₁
  simp only [id] at thr_100
  have decode_assignment := integer_combination_error_bound s h ξ η hξ cf (fun J => J.map e₃)
  have E2 := integer_combination_error_bound s h ξ η hξ (fun k :
      Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁) =>
    ci k.1 k.2.1 * c k.1 k.2.2) (fun k => k.2.1.map e₄ ∪ k.2.2.map e₁)
  rw [← pol_110] at decode_assignment
  rw [← polynomial_relation_iff] at E2
  have indexed_polynomial_row : |((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)| ≤
      finrank ℚ F * ε * SeparatingRingProjections := by
    refine (abs_trace_le_finrank_mul_height _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((house_mul_le _ _).trans ?_) (Nat.cast_nonneg _)
    exact mul_le_mul h_le_7123 h_arg_6035 (house_nonneg _) ((house_nonneg _).trans h_le_7123)
  have hS1 : ∑ J, |(cf J : ℝ)| ≤ 2 ^ a₃ * ProductCoordinateModel := by
    calc ∑ J, |(cf J : ℝ)| ≤ ∑ _J : Finset (Fin a₃), ProductCoordinateModel := Finset.sum_le_sum fun J _ => hcf J
      _ = 2 ^ a₃ * ProductCoordinateModel := by simp [Finset.card_univ]
  have hS2 : ∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      |((ci k.1 k.2.1 * c k.1 k.2.2 : ℤ) : ℝ)| ≤ finrank ℚ F * 2 ^ a₄ * h_loc_22535 * 2 ^ a₁ * (2 * G) := by
    calc _ ≤ ∑ _k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁), h_loc_22535 * (2 * G) := by
          refine Finset.sum_le_sum fun k _ => ?_
          push_cast
          rw [abs_mul]
          exact mul_le_mul (h_loc_18304 _ _) (hc _ _) (abs_nonneg _) h_le_2201
      _ = _ := by simp [Finset.card_univ]; ring
  have h_loc_1143 : ((Algebra.trace ℚ F (h * (x' : F)) : ℚ) : ℝ) =
      ((Algebra.trace ℚ F (h * ((value_1 aeval_mem_span_of_quotient_span cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, value_1 inu_100 (ci i) * value_1 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      (((Algebra.trace ℚ F (δ * (z₁ : F)) : ℚ) : ℝ) +
        ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ)) := by
    rw [h_loc_954]
    push_cast
    rw [← Rat.cast_add, ← Rat.cast_add, ← Rat.cast_add, ← map_add, ← map_add, ← map_add]
    congr 2
    ring
  refine ⟨(∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
    (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
      ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + ad_cube_apply_eq_ad_apply, ?_⟩
  rw [h_loc_16151, h_loc_1143, thr_100]
  have eq : ((∑ i, ⌊q i⌋ * n i : ℤ) : ℝ) +
      (((Algebra.trace ℚ F (h * ((value_1 aeval_mem_span_of_quotient_span cf : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((Algebra.trace ℚ F (h * ((∑ i, value_1 inu_100 (ci i) * value_1 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) +
      ((((ad_cube_apply_eq_ad_apply : ℤ) : ℚ) : ℝ) + ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ))) -
      ((((∑ i, ⌊q i⌋ * n i) + (∑ J, cf J * ξ (J.map e₃)) +
        (∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁)) + ad_cube_apply_eq_ad_apply : ℤ)) : ℝ) =
      (((Algebra.trace ℚ F (h * ((value_1 aeval_mem_span_of_quotient_span cf : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ J, cf J * ξ (J.map e₃) : ℤ) : ℝ)) +
      (((Algebra.trace ℚ F (h * ((∑ i, value_1 inu_100 (ci i) * value_1 sc (c i) : 𝓞 F) : F)) : ℚ) : ℝ) -
        ((∑ k : Fin (finrank ℚ F) × Finset (Fin a₄) × Finset (Fin a₁),
          ci k.1 k.2.1 * c k.1 k.2.2 * ξ (k.2.1.map e₄ ∪ k.2.2.map e₁) : ℤ) : ℝ)) +
      ((Algebra.trace ℚ F (((a : F) * h - δ) * (z₁ : F)) : ℚ) : ℝ) := by
    push_cast; ring
  rw [eq]
  refine (abs_add_three _ _ _).trans ?_
  have := mul_le_mul_of_nonneg_right hS1 hη
  have := mul_le_mul_of_nonneg_right hS2 hη
  linarith

end w_arith.AllDegreesForm_1.IntegralDegreeBounds
