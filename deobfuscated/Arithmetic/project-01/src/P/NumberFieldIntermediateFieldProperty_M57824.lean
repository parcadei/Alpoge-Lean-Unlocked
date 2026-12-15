module
public import P.ExistsCommonNumberFieldExtension_M12547

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

theorem number_field_intermediate_field_property : period_evaluation_compositum_of_uniformization := by
  intro h_loc_17868 hprime h_loc_13536 h_loc_7336 log_height_rat_cast_le_1 hgen _ M hM h_loc_9582 K _ A σ Ω h_mem_2487 h_arg_5416 L _ _ _ j i y h_arg_3681 hy
    h_loc_13670
  obtain ⟨U, t, u, N, parabolic_lie_automorphism_exp_of_nilpotent_ad, dif_105, exists_det_difference_representation⟩ := h_arg_5416
  haveI : (period_relation_ideal L i Ω M).IsPrime := hprime A.dim M L i Ω h_mem_2487
  obtain ⟨h_loc_14555, -, hindep⟩ := h_loc_7336 K A σ U t u N M hM parabolic_lie_automorphism_exp_of_nilpotent_ad dif_105
  have h_loc_3273 : X (standard_derivation_conditions hM) ∉ period_relation_ideal L i Ω M := h_loc_13536 A.dim M hM L i Ω h_mem_2487
  have h_loc_24386 : prime_coordinate_map M L i Ω (X (standard_derivation_conditions hM)) ≠ 0 := fun h0 =>
    h_loc_3273 (by rw [← ker_prime_coordinate_map]; exact RingHom.mem_ker.2 h0)
  have hrep : ∀ c, prime_coordinate_condition_1 M A i Ω (A.matrix_period_point u N M)
      (prime_coordinate_map M L i Ω (X c) / prime_coordinate_map M L i Ω (X (standard_derivation_conditions hM))) := fun c =>
    exists_local_coordinate_expansion h_loc_17868 h_mem_2487 hM h_loc_3273
      (log_height_rat_cast_le_1 M hM h_loc_9582 K A σ Ω U t u N h_mem_2487 ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad, dif_105, exists_det_difference_representation⟩ L j i y h_arg_3681 hy h_loc_13670 c)
  have h_loc_14759 : ∀ P : MvPolynomial (Der_100 A.dim M) L,
      aeval (fun c => prime_coordinate_map M L i Ω (X c) /
        prime_coordinate_map M L i Ω (X (standard_derivation_conditions hM))) P ∈
        evaluation_field hM (prime_coordinate_map M L i Ω) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using IntermediateField.algebraMap_mem _ a
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p c hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
  have hex : ∀ f : A.coordinate_field_of_two_families, ∃ x ∈ evaluation_field hM (prime_coordinate_map M L i Ω),
      coordinate_field_compatibility M A i Ω (A.matrix_period_point u N M) f x := by
    intro f
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    obtain ⟨eventually_zero_of_wronskian_eq_zero, -, h_ne_zero_699, h_arg_9398, h_arg_6374⟩ := exists_nonempty_open_subset (A := A) h_loc_17868 h_mem_2487 h_loc_3273
      isOpen_univ Set.univ_nonempty
    obtain ⟨P, Q, e, h, V, hP, hQ, h_arg_11285, hV, eva_108, hf, hPQ⟩ :=
      hgen M hM h_loc_9582 K A σ Ω U t u N h_mem_2487 ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad, dif_105, exists_det_difference_representation⟩ f eventually_zero_of_wronskian_eq_zero h_ne_zero_699 h_arg_9398
    obtain ⟨m, w, IsScaledOrthogonalProjection, h_arg_8582, hw, h_loc_21592, h_ne_zero_1135, h_loc_21056, h_arg_1116⟩ := polynomial_coordinate_representation i P Q hP hQ
    let ρ := prime_coordinate_map M L i Ω
    let zc := standard_derivation_conditions (g := A.dim) hM
    let D : (Fin A.dim → ℂ) → ℂ := eval_theta_polynomial i Ω M (X zc ^ e)
    have hD : ∀ z, eval_theta_polynomial i Ω M (X zc) z ≠ 0 → D z ≠ 0 := fun z hz => by
      have : D z = eval_theta_polynomial i Ω M (X zc) z ^ e := by simp [D, eval_theta_polynomial]
      rw [this]
      exact pow_ne_zero _ hz
    have h_loc_13175 : ∀ (R : MvPolynomial (Der_100 A.dim M) L) (V' : Set (Fin A.dim → ℂ)),
        (∀ z ∈ V', eval_theta_polynomial i Ω M (X zc) z ≠ 0) → represents_on_set M i Ω (ρ R / ρ (X zc) ^ e)
          (fun z => eval_theta_polynomial i Ω M R z / D z) V' :=
      fun R V' hV' => ⟨R, X zc ^ e, by rw [map_pow], fun z hz => ⟨hD z (hV' z hz), rfl⟩⟩
    let integer_constraint_entry : Fin (m + m) → period_quotient M L i Ω :=
      Fin.append (fun j => ρ (IsScaledOrthogonalProjection j) / ρ (X zc) ^ e) (fun j => ρ (h_arg_8582 j) / ρ (X zc) ^ e)
    have h_loc_4497 : ∀ q, prime_coordinate_condition_1 M A i Ω (A.matrix_period_point u N M) (integer_constraint_entry q) := by
      intro q
      induction q using Fin.addCases with
      | left j =>
        simp only [integer_constraint_entry, Fin.append_left]
        rw [homogeneous_eval_div ρ h_loc_24386 (h_loc_21592 j)]
        exact theta_coordinate_aeval_condition hrep _
      | right j =>
        simp only [integer_constraint_entry, Fin.append_right]
        rw [homogeneous_eval_div ρ h_loc_24386 (h_ne_zero_1135 j)]
        exact theta_coordinate_aeval_condition hrep _
    obtain ⟨n, a, admissible_weight_valuation_bound_1, hrv⟩ := simultaneous_coordinates_of_pointwise _ integer_constraint_entry h_loc_4497
    have h_loc_22316 : ∀ j, integer_constraint_entry (Fin.castAdd m j) = ρ (IsScaledOrthogonalProjection j) / ρ (X zc) ^ e := fun j =>
      Fin.append_left _ _ j
    have h_loc_22216 : ∀ j, integer_constraint_entry (Fin.natAdd m j) = ρ (h_arg_8582 j) / ρ (X zc) ^ e := fun j =>
      Fin.append_right _ _ j
    let map_polynomial_family_comp := Module.finBasis K L
    let d := Module.finrank K L
    let pow_mul_pow_mem : Fin m → Fin d → A.coordinate_field_of_two_families := fun j l =>
      ∑ k, algebraMap K A.coordinate_field_of_two_families (map_polynomial_family_comp.repr (a (Fin.natAdd m j) k) l) * (f * admissible_weight_valuation_bound_1 k) +
        ∑ k, algebraMap K A.coordinate_field_of_two_families (map_polynomial_family_comp.repr (-a (Fin.castAdd m j) k) l) * admissible_weight_valuation_bound_1 k
    let G : ((Fin A.dim → ℂ) → ℂ) → (Fin n → (Fin A.dim → ℂ) → ℂ) → Fin m → Fin d →
        (Fin A.dim → ℂ) → ℂ := fun hf' hh j l z =>
      ∑ k, σ (map_polynomial_family_comp.repr (a (Fin.natAdd m j) k) l) * (hf' z * hh k z) +
        ∑ k, σ (map_polynomial_family_comp.repr (-a (Fin.castAdd m j) k) l) * hh k z
    have h_loc_2252 : ∀ (V' : Set (Fin A.dim → ℂ)) (hf' : (Fin A.dim → ℂ) → ℂ)
        (hh : Fin n → (Fin A.dim → ℂ) → ℂ), A.is_coordinate_pullback (A.matrix_period_point u N M) f hf' V' →
        (∀ k, A.is_coordinate_pullback (A.matrix_period_point u N M) (admissible_weight_valuation_bound_1 k) (hh k) V') →
        ∀ j l, A.is_coordinate_pullback (A.matrix_period_point u N M) (pow_mul_pow_mem j l) (G hf' hh j l) V' := by
      intro V' hf' hh hfv h_loc_13423 j l
      exact ((A.coordinate_pullback_sum (A.matrix_period_point u N M) _ (fun k => f * admissible_weight_valuation_bound_1 k)
        (fun k z => hf' z * hh k z) fun k => hfv.mul A _ (h_loc_13423 k)).add A _
        (A.coordinate_pullback_sum (A.matrix_period_point u N M) _ admissible_weight_valuation_bound_1 hh h_loc_13423)).congr A _ fun z _ => rfl
    have h_loc_19942 : ∀ (hf' : (Fin A.dim → ℂ) → ℂ) (hh : Fin n → (Fin A.dim → ℂ) → ℂ) j z,
        ∑ l, i (map_polynomial_family_comp l) * G hf' hh j l z =
          hf' z * (∑ k, i (a (Fin.natAdd m j) k) * hh k z) -
            ∑ k, i (a (Fin.castAdd m j) k) * hh k z := by
      intro hf' hh j z
      simp only [G, mul_add, Finset.sum_add_distrib]
      rw [embedding_sum_polynomial_family map_polynomial_family_comp σ i h_arg_3681, embedding_sum_polynomial_family map_polynomial_family_comp σ i h_arg_3681 (fun k => -a (Fin.castAdd m j) k)]
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, ← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have house_zero_2 : ∀ j l, pow_mul_pow_mem j l = 0 := by
      obtain ⟨half_support_integral, h_arg_13188, hV1, hne1, hh, h_loc_13423, h_loc_6867⟩ := hrv V hV eva_108
      let e' : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
      have coefficient_linear_map_3 : (letI := σ.toAlgebra; LinearIndependent K
          fun q : Fin (d * m) => i (map_polynomial_family_comp (e'.symm q).1) * w (e'.symm q).2) := by
        letI : Algebra L ℂ := i.toAlgebra
        letI : Algebra K ℂ := σ.toAlgebra
        haveI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun k => by
          simp only [RingHom.algebraMap_toAlgebra, ← h_arg_3681, RingHom.comp_apply]
        have := (linearIndependent_smul map_polynomial_family_comp.linearIndependent hw).comp e'.symm e'.symm.injective
        convert this using 1
        funext q
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      have hY : ∀ j, ∀ z ∈ half_support_integral, (∑ k, i (a (Fin.castAdd m j) k) * hh k z) =
          eval_theta_polynomial i Ω M (IsScaledOrthogonalProjection j) z / D z ∧
          (∑ k, i (a (Fin.natAdd m j) k) * hh k z) = eval_theta_polynomial i Ω M (h_arg_8582 j) z / D z := by
        intro j z hz
        have h1 := h_loc_6867 (Fin.castAdd m j)
        have h2 := h_loc_6867 (Fin.natAdd m j)
        rw [h_loc_22316] at h1
        rw [h_loc_22216] at h2
        exact ⟨h1.coordinate_binop_cons (h_loc_13175 _ _ fun z hz => h_arg_6374 z (h_arg_11285 (h_arg_13188 hz))) z hz,
          h2.coordinate_binop_cons (h_loc_13175 _ _ fun z hz => h_arg_6374 z (h_arg_11285 (h_arg_13188 hz))) z hz⟩
      have szp_100 := hindep _ (fun q => i (map_polynomial_family_comp (e'.symm q).1) * w (e'.symm q).2)
        (fun q => pow_mul_pow_mem (e'.symm q).2 (e'.symm q).1) (fun q => G h hh (e'.symm q).2 (e'.symm q).1)
        half_support_integral hV1 hne1 coefficient_linear_map_3 (fun q => h_loc_2252 half_support_integral h hh (hf.mono A _ h_arg_13188) h_loc_13423 _ _) (fun z hz => by
          obtain ⟨hQz, h_loc_20866⟩ := hPQ z (h_arg_13188 hz)
          have hDz := hD z (h_arg_6374 z (h_arg_11285 (h_arg_13188 hz)))
          rw [show (∑ q, i (map_polynomial_family_comp (e'.symm q).1) * w (e'.symm q).2 *
              G h hh (e'.symm q).2 (e'.symm q).1 z) =
              ∑ p : Fin d × Fin m, i (map_polynomial_family_comp p.1) * w p.2 * G h hh p.2 p.1 z from
            e'.symm.sum_comp (fun p : Fin d × Fin m => i (map_polynomial_family_comp p.1) * w p.2 * G h hh p.2 p.1 z),
            Fintype.sum_prod_type, Finset.sum_comm]
          have hj : ∀ j, ∑ l, i (map_polynomial_family_comp l) * w j * G h hh j l z =
              w j * (h z * (eval_theta_polynomial i Ω M (h_arg_8582 j) z / D z) - eval_theta_polynomial i Ω M (IsScaledOrthogonalProjection j) z / D z) := by
            intro j
            rw [← ((hY j) z hz).1, ← ((hY j) z hz).2, ← h_loc_19942 h hh j z, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_congr rfl fun j _ => hj j]
          have hPz : eval (fun c => the_102 M Ω z c) P =
              ∑ j, w j * eval_theta_polynomial i Ω M (IsScaledOrthogonalProjection j) z := h_loc_21056 _
          have h_loc_18961 : eval (fun c => the_102 M Ω z c) Q =
              ∑ j, w j * eval_theta_polynomial i Ω M (h_arg_8582 j) z := h_arg_1116 _
          have key : h z * eval (fun c => the_102 M Ω z c) Q -
              eval (fun c => the_102 M Ω z c) P = 0 := by
            rw [h_loc_20866, div_mul_cancel₀ _ hQz, sub_self]
          rw [hPz, h_loc_18961] at key
          have : ∑ j, w j * (h z * (eval_theta_polynomial i Ω M (h_arg_8582 j) z / D z) -
              eval_theta_polynomial i Ω M (IsScaledOrthogonalProjection j) z / D z) =
              (h z * ∑ j, w j * eval_theta_polynomial i Ω M (h_arg_8582 j) z -
                ∑ j, w j * eval_theta_polynomial i Ω M (IsScaledOrthogonalProjection j) z) / D z := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by field_simp
          rw [this, key, zero_div])
      intro j l
      simpa [e'] using szp_100 (e' (l, j))
    obtain ⟨z₁, hz₁⟩ := eva_108
    have h_le_6457 : ∑ j, w j * eval_theta_polynomial i Ω M (h_arg_8582 j) z₁ ≠ 0 := by
      have : eval (fun c => the_102 M Ω z₁ c) Q =
          ∑ j, w j * eval_theta_polynomial i Ω M (h_arg_8582 j) z₁ := h_arg_1116 _
      rw [← this]
      exact (hPQ z₁ hz₁).1
    obtain ⟨j₀, -, degree_budget⟩ := Finset.exists_ne_zero_of_sum_ne_zero h_le_6457
    have h_ne_zero_853 : eval_theta_polynomial i Ω M (h_arg_8582 j₀) z₁ ≠ 0 := right_ne_zero_of_mul degree_budget
    have h_loc_10945 : h_arg_8582 j₀ ∉ period_relation_ideal L i Ω M := fun hmem =>
      h_ne_zero_853 ((mem_theta_ideal_iff i Ω _).1 hmem z₁)
    refine ⟨ρ (IsScaledOrthogonalProjection j₀) / ρ (h_arg_8582 j₀), ?_, ?_⟩
    · have ten_101 : ρ (X zc) ^ e ≠ 0 := pow_ne_zero _ h_loc_24386
      rw [← div_div_div_cancel_right₀ ten_101, homogeneous_eval_div ρ h_loc_24386 (h_loc_21592 j₀),
        homogeneous_eval_div ρ h_loc_24386 (h_ne_zero_1135 j₀)]
      exact div_mem (h_loc_14759 _) (h_loc_14759 _)
    · intro V₀ h_ne_zero_1096 h_ne_188
      obtain ⟨singleton_height_bound_iff, h_arg_2649, polynomial_condition_6, h_arg_7880, h_arg_3782⟩ :=
        exists_nonempty_open_subset (A := A) h_loc_17868 h_mem_2487 h_loc_10945 h_ne_zero_1096 h_ne_188
      obtain ⟨polynomial_differentiation_condition_1, h_arg_12457, polynomial_compatibility_6, h_arg_4867, h_arg_14267⟩ :=
        exists_nonempty_open_subset (A := A) h_loc_17868 h_mem_2487 h_loc_3273 polynomial_condition_6 h_arg_7880
      obtain ⟨paired_coordinate_map_2, h_arg_3569, hV2, hne2, hh, h_loc_13423, h_loc_6867⟩ := hrv polynomial_differentiation_condition_1 polynomial_compatibility_6 h_arg_4867
      obtain ⟨hf', special_linear_polynomial_derivative_bound, h_arg_8155, hV3, h_loc_8920, -, hfv⟩ := h_loc_14555 f paired_coordinate_map_2 hV2 hne2
      refine ⟨special_linear_polynomial_derivative_bound, h_arg_8155.trans (h_arg_3569.trans (h_arg_12457.trans h_arg_2649)), hV3, h_loc_8920, hf', hfv, IsScaledOrthogonalProjection j₀,
        h_arg_8582 j₀, rfl, fun z hz => ⟨h_arg_3782 z (h_arg_12457 (h_arg_3569 (h_arg_8155 hz))), ?_⟩⟩
      have h_ne_zero_1249 : ∀ z ∈ special_linear_polynomial_derivative_bound, eval_theta_polynomial i Ω M (X zc) z ≠ 0 := fun z hz => h_arg_14267 z (h_arg_3569 (h_arg_8155 hz))
      have h_loc_21694 : ∀ k, A.is_coordinate_pullback (A.matrix_period_point u N M) (admissible_weight_valuation_bound_1 k) (hh k) special_linear_polynomial_derivative_bound := fun k =>
        (h_loc_13423 k).mono A _ h_arg_8155
      have hG : ∀ l, G hf' hh j₀ l z = 0 := by
        intro l
        have wed_100 := h_loc_2252 special_linear_polynomial_derivative_bound hf' hh hfv h_loc_21694 j₀ l
        rw [house_zero_2 j₀ l] at wed_100
        have h_loc_9665 : A.is_coordinate_pullback (A.matrix_period_point u N M) (0 : A.coordinate_field_of_two_families) (fun _ => 0) special_linear_polynomial_derivative_bound := by
          simpa using A.coordinate_pullback_of_constant_embedding (A.matrix_period_point u N M) (0 : K) special_linear_polynomial_derivative_bound
        exact wed_100.plane_interpolation_bound A _ h_loc_9665 z hz
      have h_loc_544 := h_loc_19942 hf' hh j₀ z
      simp only [hG, mul_zero, Finset.sum_const_zero] at h_loc_544
      have h1 := h_loc_6867 (Fin.castAdd m j₀)
      have h2 := h_loc_6867 (Fin.natAdd m j₀)
      rw [h_loc_22316] at h1
      rw [h_loc_22216] at h2
      have e1 := (h1.mono h_arg_8155).coordinate_binop_cons (h_loc_13175 _ _ h_ne_zero_1249) z hz
      have e2 := (h2.mono h_arg_8155).coordinate_binop_cons (h_loc_13175 _ _ h_ne_zero_1249) z hz
      rw [e1, e2] at h_loc_544
      have hDz := hD z (h_ne_zero_1249 z hz)
      have hQz := h_arg_3782 z (h_arg_12457 (h_arg_3569 (h_arg_8155 hz)))
      rw [eq_div_iff hQz]
      field_simp at h_loc_544
      linear_combination -h_loc_544
  choose φ₀ h_ne_zero_883 hφ using hex
  have h_loc_13238 : ∀ f x, coordinate_field_compatibility M A i Ω (A.matrix_period_point u N M) f x → φ₀ f = x :=
    fun f x hx => (hφ f).eq h_loc_17868 h_mem_2487 hx
  have h_loc_11866 : ∀ k : K, coordinate_field_compatibility M A i Ω (A.matrix_period_point u N M)
      (algebraMap K A.coordinate_field_of_two_families k) (algebraMap L _ (algebraMap K L k)) :=
    coordinate_compatibility_algebra_map h_arg_3681
  let φ : A.coordinate_field_of_two_families →+* evaluation_field hM (prime_coordinate_map M L i Ω) :=
    { toFun := fun f => ⟨φ₀ f, h_ne_zero_883 f⟩
      map_one' := Subtype.ext (h_loc_13238 1 1 (by simpa using h_loc_11866 1))
      map_mul' := fun f f' => Subtype.ext (h_loc_13238 _ _ ((hφ f).mul (hφ f')))
      map_zero' := Subtype.ext (h_loc_13238 0 0 (by simpa using h_loc_11866 0))
      map_add' := fun f f' => Subtype.ext (h_loc_13238 _ _ ((hφ f).add (hφ f'))) }
  have h_loc_2569 : ∀ f, ((φ f : evaluation_field hM (prime_coordinate_map M L i Ω)) :
      period_quotient M L i Ω) = φ₀ f := fun f => rfl
  refine ⟨period_quotient M L i Ω, inferInstance, inferInstance, prime_coordinate_map M L i Ω, φ,
    prime_period_evaluation_compatible M L i Ω, ?_, ?_, ?_⟩
  · exact RingHom.ext fun k => Subtype.ext (h_loc_13238 _ _ (h_loc_11866 k))
  · intro n x hx
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    let map_polynomial_family_comp := Module.finBasis K L
    rw [Fintype.linearIndependent_iff] at hx
    apply linear_independent_of_sum_eq_zero
    intro g hg
    obtain ⟨V, -, hV, eva_108, h, hh⟩ := coordinate_field_compatibility.exists_common_number_field_extension n x (fun k => φ₀ (x k))
      (fun k => hφ (x k)) Set.univ isOpen_univ Set.univ_nonempty
    have house_zero_2 : ∑ k, algebraMap L (period_quotient M L i Ω) (g k) * φ₀ (x k) = 0 := by
      have := congrArg Subtype.val hg
      rw [AddSubmonoidClass.coe_finset_sum] at this
      exact this
    have h_ne_126 := represents_on_set_linear_combination eva_108 g (fun k => φ₀ (x k)) h (fun k => (hh k).2)
    rw [house_zero_2] at h_ne_126
    have h_loc_8439 : represents_on_set M i Ω (0 : period_quotient M L i Ω) (fun _ => 0) V := by
      simpa using represents_algebra_map M i Ω (0 : L) V
    have hsum : ∀ z ∈ V, ∑ k, i (g k) * h k z = 0 := h_ne_126.coordinate_binop_cons h_loc_8439
    let cc : Fin n → Fin (Module.finrank K L) → K := fun k l => map_polynomial_family_comp.repr (g k) l
    have hig : ∀ k, i (g k) = ∑ l, σ (cc k l) * i (map_polynomial_family_comp l) := by
      intro k
      conv_lhs => rw [← map_polynomial_family_comp.sum_repr (g k)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, ← h_arg_3681]
      rfl
    have coefficient_linear_map_3 : (letI := σ.toAlgebra; LinearIndependent K fun l => i (map_polynomial_family_comp l)) := by
      letI := σ.toAlgebra
      let e : L →ₗ[K] ℂ :=
        { toFun := i
          map_add' := map_add i
          map_smul' := fun k ℓ => by
            simp only [Algebra.smul_def, map_mul, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
              ← h_arg_3681, RingHom.comp_apply] }
      exact map_polynomial_family_comp.linearIndependent.map' e (LinearMap.ker_eq_bot.2 i.injective)
    have szp_100 := hindep _ (fun l => i (map_polynomial_family_comp l))
      (fun l => ∑ k, algebraMap K A.coordinate_field_of_two_families (cc k l) * x k)
      (fun l z => ∑ k, σ (cc k l) * h k z) V hV eva_108 coefficient_linear_map_3
      (fun l => A.coordinate_pullback_sum (A.matrix_period_point u N M) (fun k => cc k l) x h fun k => (hh k).1)
      (fun z hz => by
        rw [← hsum z hz]
        simp only [hig, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have hcc : ∀ l k, cc k l = 0 := fun l =>
      hx (fun k => cc k l) (by simpa [Algebra.smul_def] using szp_100 l)
    intro k
    exact map_polynomial_family_comp.ext_elem fun l => by rw [map_zero, Finsupp.zero_apply]; exact hcc l k
  · let S := Subfield.closure
      (Set.range (algebraMap L (evaluation_field hM (prime_coordinate_map M L i Ω))) ∪ Set.range φ)
    let S' : Subfield (period_quotient M L i Ω) :=
      S.map (evaluation_field hM (prime_coordinate_map M L i Ω)).val.toRingHom
    have h_loc_17299 : ∀ a : L, algebraMap L (period_quotient M L i Ω) a ∈ S' := fun a =>
      Subfield.mem_map.2 ⟨algebraMap L (evaluation_field hM (prime_coordinate_map M L i Ω)) a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
    have h_mem_1018 : ∀ f, φ₀ f ∈ S' := fun f =>
      Subfield.mem_map.2 ⟨φ f, Subfield.subset_closure (Or.inr ⟨f, rfl⟩), h_loc_2569 f⟩
    have h_loc_12721 : ∀ c, prime_coordinate_map M L i Ω (X c) /
        prime_coordinate_map M L i Ω (X (standard_derivation_conditions hM)) ∈ S' := by
      intro c
      obtain ⟨eventually_zero_of_wronskian_eq_zero, -, h_ne_zero_699, h_arg_9398, h_arg_6374⟩ := exists_nonempty_open_subset (A := A) h_loc_17868 h_mem_2487 h_loc_3273
        isOpen_univ Set.univ_nonempty
      obtain ⟨n, a, f, extended_function_family⟩ := log_height_rat_cast_le_1 M hM h_loc_9582 K A σ Ω U t u N h_mem_2487
        ⟨parabolic_lie_automorphism_exp_of_nilpotent_ad, dif_105, exists_det_difference_representation⟩ L j i y h_arg_3681 hy h_loc_13670 c
      obtain ⟨h, V, h_arg_11285, hV, eva_108, hf, hrel⟩ := extended_function_family eventually_zero_of_wronskian_eq_zero h_ne_zero_699 h_arg_9398
      obtain ⟨V', h_le_4693, hV', hne', h', hh'⟩ := coordinate_field_compatibility.exists_common_number_field_extension n f
        (fun k => φ₀ (f k)) (fun k => hφ (f k)) V hV eva_108
      have hsum := represents_on_set_linear_combination hne' a (fun k => φ₀ (f k)) h' (fun k => (hh' k).2)
      have h_loc_14826 : represents_on_set M i Ω
          (prime_coordinate_map M L i Ω (X c) / prime_coordinate_map M L i Ω (X (standard_derivation_conditions hM)))
          (fun z => ∑ k, i (a k) * h' k z) V' := by
        refine ⟨X c, X (standard_derivation_conditions hM), rfl, fun z hz => ⟨h_arg_6374 z (h_arg_11285 (h_le_4693 hz)), ?_⟩⟩
        have e1 : ∀ k, h' k z = h k z := fun k =>
          (hh' k).1.plane_interpolation_bound A _ ((hf k).mono A _ h_le_4693) z hz
        simp only [e1, eval_theta_polynomial_var]
        rw [← hrel z (h_le_4693 hz)]
        rfl
      rw [← hsum.eq h_loc_17868 h_mem_2487 hV' hne' h_loc_14826]
      exact sum_mem fun k _ => mul_mem (h_loc_17299 _) (h_mem_1018 _)
    let I' := S'.toIntermediateField h_loc_17299
    have hle : evaluation_field hM (prime_coordinate_map M L i Ω) ≤ I' := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨c, rfl⟩; exact h_loc_12721 c)
    refine eq_top_iff.2 fun s _ => ?_
    have hs : (s : period_quotient M L i Ω) ∈ S' := hle s.2
    obtain ⟨s', hs', hss'⟩ := hs
    have : s' = s := Subtype.ext hss'
    exact this ▸ hs'


end w_arith.AbelianHeights_1
