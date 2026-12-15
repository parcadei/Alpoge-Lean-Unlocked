import P.SmoothHomogeneousPresentation_M33250
import P.LocalRingMulMem_M85116
import P.ExistsNonzeroMinorOfLinearIndependent_M38823

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ProjectiveImageCriterion k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem coe_ne_zero_of_not_mem_prime_1 {A : Subalgebra k K} {q : PrimeSpectrum A} {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 :=
  fun h => ht (by
    rw [show t = 0 from Subtype.ext h]
    exact q.asIdeal.zero_mem)

theorem initial_space_eq_span (D : PrimitiveElementDerivationData Y₀ Y g d b₀) :
    chart_submodule Y₀ Y g d b₀ 0 = Submodule.span (Y.exists_chart_for_parameter_fiber 0) (Set.range D.ν) := by
  rw [D.pointwise_bound 0]
  simp [Y.x_zero]

theorem forms_eq_span_frame (D : PrimitiveElementDerivationData Y₀ Y g d b₀) :
    formsOn_1 Y₀ Y g d b₀ 0 = Submodule.span (Y.exists_chart_for_parameter_fiber 0) (Set.range D.ω) := by
  rw [D.omega_comparison 0]
  simp [Y.x_zero]

theorem exists_local_denominators_of_smooth [CharZero k] (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) :
    ∃ (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber 0)) (v : Module.Basis (Fin (n + 1)) K (polynomial_data_5 k K)),
      (∀ m, ∃ t : Y.exists_chart_for_parameter_fiber 0, t ∉ q.asIdeal ∧ (t : K) • v m ∈ chart_submodule Y₀ Y g d b₀ 0) ∧
      ∀ w ∈ chart_submodule Y₀ Y g d b₀ 0, ∀ m, v.repr w m ∈ Y.localRing_1 0 q := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Y.exists_chart_for_parameter_fiber 0)
  obtain ⟨z, a, l, hloc⟩ := hS.exists_chart_denominator_outside_prime 0 ⟨M, hM.isPrime⟩ hM
  obtain ⟨-, v, -, -, -, -, hgen, hreg⟩ :=
    exists_local_coordinate_derivations_1 hS.trdeg hloc
  exact ⟨_, v, hgen, hreg⟩

theorem exists_frame_expansion_of_derivation [CharZero k] (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀)
    (D : PrimitiveElementDerivationData Y₀ Y g d b₀) (E : Derivation k K K) :
    ∃ c : Fin D.R → K, ∑ i, c i • D.ν i = (E, 0) := by
  obtain ⟨q, v, hgen, -⟩ := exists_local_denominators_of_smooth hS
  have htop : Submodule.span K (Set.range D.ν) = ⊤ := by
    rw [eq_top_iff, ← v.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    obtain ⟨t, ht, htv⟩ := hgen m
    rw [initial_space_eq_span D] at htv
    have h1 : (t : K) • v m ∈ Submodule.span K (Set.range D.ν) :=
      Submodule.span_le_restrictScalars (Y.exists_chart_for_parameter_fiber 0) K _ htv
    have h2 := Submodule.smul_mem _ (t : K)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (coe_ne_zero_of_not_mem_prime_1 ht), one_smul] at h2
  have hE : ((E, 0) : polynomial_data_5 k K) ∈ Submodule.span K (Set.range D.ν) := htop ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun K).1 hE

theorem eq_zero_of_frame_forms_vanish [CharZero k] (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (D : PrimitiveElementDerivationData Y₀ Y g d b₀)
    (w : polynomial_data_5 k K) (hw : ∀ a, D.ω a w = 0) : w = 0 := by
  classical
  obtain ⟨q, v, -, hreg⟩ := exists_local_denominators_of_smooth hS
  have hden : ∀ i m, ∃ s : Y.exists_chart_for_parameter_fiber 0, s ∉ q.asIdeal ∧ (s : K) * v.repr (D.ν i) m ∈ Y.exists_chart_for_parameter_fiber 0 :=
    fun i m => hreg _ (by rw [initial_space_eq_span D]; exact Submodule.subset_span ⟨i, rfl⟩) m
  choose σ hσ h_loc_19032 using hden
  have exists_det_difference_representation : Submodule.span K (Set.range D.ω) ≤
      LinearMap.ker (Module.Dual.eval K (polynomial_data_5 k K) w) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [hw a]
  refine v.ext_elem_iff.2 fun m => ?_
  let S : Y.exists_chart_for_parameter_fiber 0 := ∏ i, σ i m
  have h_loc_16225 : S ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hσ i m hi
  have hSK : (S : K) = ∏ i, (σ i m : K) := map_prod (Y.exists_chart_for_parameter_fiber 0).val _ _
  have hφ : (S : K) • v.coord m ∈ formsOn_1 Y₀ Y g d b₀ 0 := by
    change ∀ w' ∈ chart_submodule Y₀ Y g d b₀ 0, ((S : K) • v.coord m) w' ∈ Y.exists_chart_for_parameter_fiber 0
    intro w' hw'
    rw [initial_space_eq_span D] at hw'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.exists_chart_for_parameter_fiber 0)).1 hw'
    simp only [Subalgebra.smul_def, map_sum, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul]
    refine sum_mem fun i _ => ?_
    have hsplit : (S : K) = (σ i m : K) * ∏ i' ∈ Finset.univ.erase i, (σ i' m : K) := by
      rw [hSK]
      exact (Finset.mul_prod_erase _ (fun i' => (σ i' m : K)) (Finset.mem_univ i)).symm
    have : (c i : K) * ((S : K) * v.repr (D.ν i) m) =
        (c i : K) * (∏ i' ∈ Finset.univ.erase i, (σ i' m : K)) *
          ((σ i m : K) * v.repr (D.ν i) m) := by
      rw [hsplit]
      ring
    rw [this]
    exact mul_mem (mul_mem (c i).2 (prod_mem fun i' _ => (σ i' m).2)) (h_loc_19032 i m)
  have h_loc_7227 : (S : K) • v.coord m ∈ Submodule.span K (Set.range D.ω) :=
    Submodule.span_le_restrictScalars (Y.exists_chart_for_parameter_fiber 0) K _ (by rw [← forms_eq_span_frame D]; exact hφ)
  have h0 := exists_det_difference_representation h_loc_7227
  rw [LinearMap.mem_ker, Module.Dual.eval_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h0
  simpa using (mul_eq_zero.1 h0).resolve_left (coe_ne_zero_of_not_mem_prime_1 h_loc_16225)

theorem frame_coefficient_determinant_formula [CharZero k] (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (D : PrimitiveElementDerivationData Y₀ Y g d b₀)
    (E : Fin n → Derivation k K K) (hE : LinearIndependent K E) :
    ∃ α, row_100 (augmented_derivation_rows (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E)
      α ≠ 0 := by
  let L : polynomial_data_5 k K →ₗ[K] (Fin D.P → K) := LinearMap.pi fun a => D.ω a
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact eq_zero_of_frame_forms_vanish hS D w fun a => congrFun hw a
  have hrows : LinearIndependent K (derivation_polynomial_family E) := by
    have h_loc_24996 :
        (fun j => ((E j, 0) : polynomial_data_5 k K)) = LinearMap.inl K (Derivation k K K) K ∘ E := by
      funext j
      simp
    unfold derivation_polynomial_family
    rw [linearIndependent_finCons]
    refine ⟨h_loc_24996 ▸ hE.map' (LinearMap.inl K (Derivation k K K) K) Submodule.ker_inl, ?_⟩
    intro h
    have hle : Submodule.span K (Set.range fun j => ((E j, 0) : polynomial_data_5 k K)) ≤
        LinearMap.range (LinearMap.inl K (Derivation k K K) K) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨E j, rfl⟩
    obtain ⟨y, hy⟩ := hle h
    simpa using congrArg Prod.snd hy
  have hB : augmented_derivation_rows (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E =
      L ∘ derivation_polynomial_family E := by
    funext i a
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [augmented_derivation_rows, derivation_polynomial_family, L]
  rw [hB]
  exact exists_nonzero_minor_of_linear_independent_2 _ (hrows.map' L hL)

theorem chart_derivation_valuation_bound {b₁ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    {O : ValuationSubring K} (hb : Y₀.exists_chart_for_parameter_fiber b₁ ≤ Y.exists_chart_for_parameter_fiber b)
    (hch : ∀ w ∈ Y.exists_chart_for_parameter_fiber b, w ∈ O) (h_mem_1177 : ∀ w ∈ Y.localRing_1 b q, w ∈ O)
    (hloc : projective_fiber_condition Y₀ Y g d b₁ b q z a l) (hoff : OffBoundary_1 g d Y₀.x O) (m : Fin n)
    (hm : 0 < a m) : O.valuation (z m) = 1 := by
  have h_mem_1528 : ∀ i, Y₀.x i / Y₀.x b₁ ∈ O := fun i => hch _ (hb (div_coordinate_mem_chart_1 Y₀ b₁ i))
  obtain ⟨l', hl'⟩ := hoff b₁ (Y₀.x_ne b₁) h_mem_1528
  have hz : ∀ i, z i ∈ O := fun i => h_mem_1177 _ (hloc.1 i).1
  have uniformizer_ne_zero_1 : ∏ i, z i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hloc.1 i).2.1
  have hquot : aeval Y₀.x (g l') / Y₀.x b₁ ^ d / ∏ i, z i ^ a i ∈ O := h_mem_1177 _ (hloc.2.2.2.2 l')
  have hsplit : ∏ i, z i ^ a i =
      z m * (z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    exact (Finset.mul_prod_erase _ (fun i => z i ^ a i) (Finset.mem_univ m)).symm
  have h_mem_588 : z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i ∈ O :=
    mul_mem (pow_mem (hz m) _) (prod_mem fun i _ => pow_mem (hz i) _)
  have h1 : O.valuation (∏ i, z i ^ a i) ≤ O.valuation (z m) := by
    rw [hsplit, map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 h_mem_588)
  have h2 : O.valuation (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) ≤ O.valuation (∏ i, z i ^ a i) := by
    rw [← div_mul_cancel₀ (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) uniformizer_ne_zero_1, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hquot)
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hz m)) (hl'.trans (h2.trans h1))

theorem unit_scaled_form_membership (D : PrimitiveElementDerivationData Y₀ Y g d b₀) {b : Fin (Y.M + 1)} {O : ValuationSubring K}
    (hch : ∀ w ∈ Y.exists_chart_for_parameter_fiber b, w ∈ O) {w : polynomial_data_5 k K} {t : Y.exists_chart_for_parameter_fiber b}
    (ht : O.valuation (t : K) = 1) (hlo_166 : (t : K) • w ∈ chart_submodule Y₀ Y g d b₀ b) (a' : Fin D.P) :
    ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w ∈ O := by
  have hω : (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a' ∈ formsOn_1 Y₀ Y g d b₀ b := by
    rw [D.omega_comparison b]
    exact Submodule.subset_span ⟨a', rfl⟩
  have h1 : ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') ((t : K) • w) ∈ Y.exists_chart_for_parameter_fiber b :=
    (show ∀ w' ∈ chart_submodule Y₀ Y g d b₀ b, ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w' ∈ Y.exists_chart_for_parameter_fiber b from hω)
      _ hlo_166
  rw [map_smul, smul_eq_mul] at h1
  have exc_101 : (t : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  have hti : (t : K)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, ht, inv_one]
  rw [← inv_mul_cancel_left₀ exc_101 (((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w)]
  exact mul_mem hti (hch _ h1)

theorem augmented_frame_matrix_identity [CharZero k] (hS : SmoothHomogeneousPresentation Y₀ Y g d n b₀) (D : PrimitiveElementDerivationData Y₀ Y g d b₀) :
    derivation_pairing_condition Y₀ Y g d n ((n + 1) * (D.kf + 1)) (fun a => (D.ω a).comp (LinearMap.inl K _ _))
      (fun a => D.ω a (0, 1)) := by
  classical
  refine ⟨fun E hE => frame_coefficient_determinant_formula hS D E hE, ?_⟩
  intro O hO b hb
  have hch : ∀ w ∈ Y.exists_chart_for_parameter_fiber b, w ∈ O := fun w hw => chart_mem_valuation_ring hO hb hw
  obtain ⟨q, h_loc_19743, hq⟩ := exists_maximal_center_with_unit_complement hch
  have h_mem_1177 : ∀ w ∈ Y.localRing_1 b q, w ∈ O := fun w hw => local_ring_mem_valuation_ring hch hq hw
  obtain ⟨z, a, l, hloc⟩ := hS.exists_chart_denominator_outside_prime b q h_loc_19743
  obtain ⟨F, v, -, -, wed_100, h_loc_10914, hgen, -⟩ :=
    exists_local_coordinate_derivations_1 hS.trdeg hloc
  have hu0 : ∀ m, ∃ u : K, (u = z m ∨ u = z m + 1) ∧ u ≠ 0 ∧ u ∈ Y.localRing_1 b q ∧
      u⁻¹ ∈ Y.localRing_1 b q := fun m => exists_local_unit_of_add_one (hloc.1 m).1
  choose u hu using hu0
  refine ⟨fun m => if 0 < a m then z m else u m, fun i => ?_, fun α => ?_⟩
  · by_cases hi : 0 < a i
    · simp only [hi, ite_true]
      exact ⟨(hloc.1 i).2.1, fun hoff =>
        chart_derivation_valuation_bound (hS.indicator_transform_mono b) hch h_mem_1177 hloc hoff i hi⟩
    · simp only [hi, ite_false]
      exact ⟨(hu i).2.1, fun _ =>
        valuation_eq_one_of_inverse_mem (h_mem_1177 _ (hu i).2.2.1) (h_mem_1177 _ (hu i).2.2.2) (hu i).2.1⟩
  · let W : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun m c => ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω (α c)) (v m)
    have h_mem_566 : W.det ∈ O := by
      have hmem : ∀ m c, W m c ∈ O := by
        intro m c
        obtain ⟨t, ht, htv⟩ := hgen m
        exact unit_scaled_form_membership D hch (hq t ht) htv (α c)
      let W' : Matrix (Fin (n + 1)) (Fin (n + 1)) O := Matrix.of fun m c => ⟨W m c, hmem m c⟩
      have dif_105 : W.det = O.subtype W'.det := by
        rw [RingHom.map_det]
        rfl
      rw [dif_105]
      exact (W'.det).2
    refine ⟨(∏ m, if 0 < a m then 1 else u m) * W.det, mul_mem (prod_mem fun m _ => ?_) h_mem_566,
      fun E => ?_⟩
    · split_ifs
      · exact one_mem O
      · exact h_mem_1177 _ (hu m).2.2.1
    · have h0 : v 0 = (0, 1) := by
        rw [wed_100]
        rfl
      rw [augmented_forms_determinant v D.ω E α, repr_det_eq_successor_minor v h0 E]
      have height_bihomogeneous_le : (Matrix.of fun j m => v.repr (E j, 0) m.succ) =
          Matrix.of fun j m => E j (z m) / indexed_monomial_value z a m := by
        ext j m
        simp [(h_loc_10914 (E j) 0).2 m]
      rw [height_bihomogeneous_le, logarithmic_jacobian_factorization E z (indexed_monomial_value z a) (fun m => if 0 < a m then z m else u m)
        (fun m => if 0 < a m then 1 else u m) ?_]
      · have hW : (Matrix.of fun m c => D.ω (α c) (v m)) = (Y.x b ^ (D.kf + 1)) • W := by
          ext m c
          simp [W, mul_inv_cancel_left₀ (pow_ne_zero _ (Y.x_ne b))]
        rw [hW, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm (D.kf + 1)]
        ring
      · intro j m
        by_cases hm : 0 < a m
        · simp [indexed_monomial_value, hm]
        · have hum := (hu m).2.1
          have hE : E j (u m) = E j (z m) := by
            rcases (hu m).1 with h | h <;> simp [h]
          simp only [indexed_monomial_value, hm, ite_false, div_one]
          rw [div_mul_cancel₀ _ hum, hE]

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
