import P.UniformHypersurfaceHypotheses_M11232
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
set_option autoImplicit false

namespace ProjectiveVarieties_1.K.extend_with_witnesses
open Matrix IntermediateField Set UniformBounds_1 ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem exists_valuation_extension_adjoin (A : Subalgebra k E) (e : E) (eA : e ∈ A) (e0 : e ≠ 0) (T : Set E) (hT : ∀ t ∈ T, e * t ∈ A) (top : adjoin k T = ⊤) :
    IsFractionRing A E := by
  have h : ∀ x ∈ adjoin k T, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
    intro x hx
    induction hx using adjoin_induction with
    | mem t ht => exact ⟨e * t, hT t ht, e, eA, e0, (mul_div_cancel_left₀ t e0).symm⟩
    | algebraMap c => exact ⟨_, A.algebraMap_mem c, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, exi_122, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', h_loc_8465, rfl⟩ := hy
      exact ⟨_, add_mem (mul_mem ha hb') (mul_mem hb ha'), _, mul_mem hb hb', mul_ne_zero exi_122 h_loc_8465, div_add_div _ _ exi_122 h_loc_8465⟩
    | inv x _ hx =>
      obtain ⟨a, ha, b, hb, exi_122, rfl⟩ := hx
      by_cases a0 : a = 0
      · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [a0]⟩
      · exact ⟨b, hb, a, ha, a0, inv_div _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, exi_122, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', h_loc_8465, rfl⟩ := hy
      exact ⟨_, mul_mem ha ha', _, mul_mem hb hb', mul_ne_zero exi_122 h_loc_8465, div_mul_div_comm _ _ _ _⟩
  refine IsFractionRing.of_field A E fun x => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h x (top ▸ mem_top)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

structure ScaledLaurentMonomialData (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)) : Prop where
  bounded_complexity_of_uniform_implication : ∀ O ∈ 𝓛, DualDerivationBasis k O ∧ ∀ a ∈ A, a ∈ O
  fin : ∀ f, {O ∈ 𝓛 | f ∉ O}.Finite
  keep : ∀ δ : Derivation k E E, (∀ a ∈ A, δ a ∈ A) → ∀ O ∈ 𝓛, ∀ a ∈ O, δ a ∈ O
  ball_subset_of_local_bounds : ∀ q, (∀ O ∈ 𝓛, q ∈ O) → ∀ O : ValuationSubring E, (∀ a ∈ A, a ∈ O) → q ∈ O

theorem ScaledLaurentMonomialData.finite_exceptional_derivation_places {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (h : ScaledLaurentMonomialData A 𝓛) (fg : A.FG) (fr : IsFractionRing A E)
    (δ : Derivation k E E) : {O ∈ 𝓛 | ¬ weighted_witt_matrix_condition δ O univ}.Finite := by
  obtain ⟨s, hs⟩ := fg
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s fun x => δ x
  have c0 : ((c : A) : E) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero c.2 (Subtype.ext h0)
  have h1 : ∀ a ∈ A, (((c : A) : E) • δ) a ∈ A := by
    intro a ha
    have ha' : a ∈ Algebra.adjoin k (s : Set E) := hs.symm ▸ ha
    clear ha
    induction ha' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, hb⟩ := hc x hx
      have e : (((c : A) : E) • δ) x = (b : E) := hb.symm
      rw [e]; exact b.2
    | algebraMap r => rw [Derivation.map_algebraMap]; exact A.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y homogeneous_relation_matrix my hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hs ▸ homogeneous_relation_matrix) hy) (mul_mem (hs ▸ my) hx)
  refine (h.fin ((c : A) : E)⁻¹).subset fun O hO => ⟨hO.1, fun hi => hO.2 fun a _ ha => ?_⟩
  have h2 := mul_mem hi (h.keep _ h1 O hO.1 a ha)
  rwa [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c0] at h2

theorem jacobian_of_dual_coordinates (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) :
    O.valuation (eval_complexity_bound D u) ≤ 1 :=
  eval_le_of_perm_products u fun _ => Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _)

theorem valuation_eval_complexity_le (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) (i : Fin n)
    (γ : O.ValueGroup) (hi : ∀ a, O.valuation (D a (u i)) ≤ γ) : O.valuation (eval_complexity_bound D u) ≤ γ :=
  eval_le_of_perm_products u fun τ => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _))).trans (hi _)

theorem tangent_1 [CharZero k] (O : ValuationSubring E) (hO : DualDerivationBasis k O) (δ : Derivation k E E) (hδ : ∀ a ∈ O, δ a ∈ O) (e : E) (e0 : e ≠ 0)
    (e1 : O.valuation e < 1) (he : δ e / e ∈ O) (x : E) (hx : O.valuation x < 1) : O.valuation (δ x) < 1 := by
  have := hO.1
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k E
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have eva_101 : e ∈ O := (O.valuation_le_one_iff e).1 e1.le
  have mem_valuation_subring : x ∈ O := (O.valuation_le_one_iff x).1 hx.le
  have p1 : O.valuation (p : E) < 1 := (O.valuation_lt_one_iff p).1 (by
    rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self p)
  have p0 : (p : E) ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  obtain ⟨a, ε, hε⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨e, eva_101⟩ : O)) (fun h => e0 (congrArg Subtype.val h)) hp
  have h1 : e = ((ε : O) : E) * (p : E) ^ a := congrArg Subtype.val hε
  have h2 : ((ε : O) : E) * ((ε⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val ε.mul_inv
  have ε0 : ((ε : O) : E) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h3 : ((ε : O) : E)⁻¹ ∈ O := by rw [inv_eq_of_mul_eq_one_right h2]; exact Subtype.prop _
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
    rcases a with _ | b
    · rw [h1, pow_zero, mul_one, O.valuation_unit] at e1
      exact absurd e1 (lt_irrefl _)
    · exact ⟨b, rfl⟩
  have exi_122 : ((b : E) + 1) ≠ 0 := Nat.cast_add_one_ne_zero b
  have h4 : ((b : E) + 1)⁻¹ ∈ O := by simpa using hO.2 ((b : k) + 1)⁻¹
  have h5 : δ p = p * (((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹)) := by
    rw [h1, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have abv_100 := mul_mem h4 (sub_mem he (mul_mem (hδ _ (ε : O).2) h3))
  generalize ((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹) = r at h5 abv_100
  have h7 : (⟨x, mem_valuation_subring⟩ : O) ∈ Ideal.span {p} := hp.maximalIdeal_eq ▸ (O.valuation_lt_one_iff ⟨x, mem_valuation_subring⟩).2 hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h7
  have h_loc_9582 : x = (p : E) * c := congrArg Subtype.val hc
  have h_loc_102 : δ x = p * (δ c + c * r) := by rw [h_loc_9582, Derivation.leibniz, h5, smul_eq_mul, smul_eq_mul]; ring
  rw [h_loc_102, map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (add_mem (hδ _ c.2) (mul_mem c.2 abv_100)))).trans_lt p1

variable [CharZero k] {z : Fin n → E} {D : Fin n → Derivation k E E}

theorem differential_span_of_derivation_stability (F : OrthogonalTripotentDecomposition z D) (D' : Fin n → Derivation k E E) (u : Fin n → E) : eval_complexity_bound D' u = eval_complexity_bound D' z * eval_complexity_bound D u := by
  have := F.coefficient_property_of_finite_expansion
  exact eval_embedding_factorization F.dual (AlgHom.id k E) D' u

theorem derivation_frame_base_change (F : OrthogonalTripotentDecomposition z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (h : ∀ b, ∀ a ∈ O, D' b a ∈ O) {M : ℕ} {g : E}
    (hg : EtaleSolution D O M g 1) : g * eval_complexity_bound D' z ^ M ∈ O := by
  obtain ⟨u, hu, h1⟩ := hg
  have h2 := jacobian_of_dual_coordinates D' O u fun a b => h a _ (hu b)
  rw [differential_span_of_derivation_stability F, map_mul] at h2
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rw [one_mul] at h1
  refine (mul_le_mul' h1 le_rfl).trans ?_
  rw [← mul_pow, mul_comm]
  exact pow_le_one' h2 M

theorem valuation_bound_of_eval (F : OrthogonalTripotentDecomposition z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (π : E) (h_loc_21154 : π ≠ 0)
    (h_loc_14093 : O.valuation π ≤ 1) (h : O.valuation (eval_complexity_bound D' u) ≤ O.valuation π) {M s : ℕ} (hs : s ≤ M) {g : E}
    (hg : O.valuation (g * π ^ s) ≤ O.valuation (eval_complexity_bound D u) ^ M) : g * eval_complexity_bound D' z ^ M ∈ O := by
  have p0 : 0 < O.valuation π ^ M := pow_pos (O.valuation.pos_iff.2 h_loc_21154) M
  rw [differential_span_of_derivation_stability F, map_mul] at h
  rw [map_mul, map_pow] at hg
  rw [← O.valuation_le_one_iff, map_mul, map_pow, ← mul_le_mul_iff_left₀ p0, one_mul]
  calc O.valuation g * O.valuation (eval_complexity_bound D' z) ^ M * O.valuation π ^ M
      = O.valuation (eval_complexity_bound D' z) ^ M * (O.valuation g * O.valuation π ^ M) := by rw [mul_comm (O.valuation g), mul_assoc]
    _ ≤ O.valuation (eval_complexity_bound D' z) ^ M * O.valuation (eval_complexity_bound D u) ^ M :=
        mul_le_mul' le_rfl ((mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' h_loc_14093 hs)).trans hg)
    _ ≤ O.valuation π ^ M := by rw [← mul_pow]; exact pow_le_pow_left' h M

theorem valuation_bound_of_derivation_stability (dvd_of_locally_bounded_ratio : valuation_comparison_principle_1) (F : OrthogonalTripotentDecomposition z D) {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (c : ScaledLaurentMonomialData A 𝓛) (D' : Fin n → Derivation k E E)
    (hD : ∀ b, ∀ a ∈ A, D' b a ∈ A) (wei_121 : eval_complexity_bound D' z ≠ 0) (q : E)
    (hq : ∀ O ∈ 𝓛, ∀ (u : Fin n → E) i, is_valuation_minimal k O u i → siegel_uniformization_1 O (u i) → q ∈ O) (O : ValuationSubring E) (hO : ∀ a ∈ A, a ∈ O) : q ∈ O := by
  refine c.ball_subset_of_local_bounds q (fun O' h' => ?_) O hO
  rcases dvd_of_locally_bounded_ratio k E F.fg (Fin n) z D F O' (c.bounded_complexity_of_uniform_implication O' h').1 with h | ⟨u, i, h1, h2⟩
  · have := derivation_frame_base_change F D' O' (fun b => c.keep _ (hD b) O' h') (h (q / eval_complexity_bound D' z))
    rwa [pow_one, div_mul_cancel₀ _ wei_121] at this
  · exact hq O' h' u i h1 h2

omit [CharZero k] in
theorem etale_solution_succ {O : ValuationSubring E} (h : ∀ a, EtaleSolution D O 1 a 1) (M : ℕ) (g : E) : EtaleSolution D O (M + 1) g 1 := by
  simpa using ((h 1).pow M).mul (h g)

theorem prime_specialization_of_uniformizer (o : UniformHypersurfaceHypotheses) (ex : ∀ A : Subalgebra k E, A.FG → IsFractionRing A E → ∃ 𝓛, ScaledLaurentMonomialData A 𝓛) {q : ℕ} (y : Fin q → E)
    (μ : ValuationSubring E → ℕ) (F : OrthogonalTripotentDecomposition z D) (mem_of_iterate_smul_relation : valuation_multiplicity_condition k y μ) : ∃ 𝒜, SmoothValuationAtlas D μ 𝒜 := by
  obtain ⟨q₁, P, A, z₁, D₁, hA, isa_101⟩ := o.valuation_field_condition_28 k E (range y) (finite_range y) mem_of_iterate_smul_relation.1
  obtain ⟨q₂, B, e, D₂, z₂, hB, coordinate_transform⟩ := o.projective_valuation_data k E n z (range y) F.fg F.tb (finite_range y)
  obtain rfl : P = n := by
    obtain ⟨ν, -⟩ := isa_101 ⊤ (fun _ => trivial) fun _ _ => trivial
    have := (hA ν).2.2.1.tb.cardinalMk_eq_trdeg.trans F.tb.cardinalMk_eq_trdeg.symm
    simpa using this
  have transformed_component : ∀ ν, IsFractionRing (A ν) E := fun ν =>
    exists_valuation_extension_adjoin (A ν) 1 (one_mem _) one_ne_zero _ (fun t ht => by rw [one_mul]; exact (hA ν).2.1 ht) mem_of_iterate_smul_relation.1
  have spec_sup_to_inverse : ∀ ν, IsFractionRing (B ν) E := fun ν => exists_valuation_extension_adjoin (B ν) (e ν) (hB ν).2.1 (hB ν).2.2.1 _ (hB ν).2.2.2.1 mem_of_iterate_smul_relation.1
  choose residue_subspace_relation h_loc_14464 using fun ν => ex (A ν) (hA ν).1 (transformed_component ν)
  choose valued_field_specialization_condition h_loc_12512 using fun ν => ex (B ν) (hB ν).1 (spec_sup_to_inverse ν)
  have h_loc_19335 : ∀ p : ValuationSubring E → Prop, (∀ ν, {O ∈ residue_subspace_relation ν | p O}.Finite) → (∀ ν, {O ∈ valued_field_specialization_condition ν | p O}.Finite) →
      {O ∈ {O : ValuationSubring E | (∃ (u : Fin P → E) (i : Fin P), is_valuation_minimal k O u i ∧ siegel_uniformization_1 O (u i)) ∧
        ((∃ ν, O ∈ residue_subspace_relation ν) ∨ (∃ ν, O ∈ valued_field_specialization_condition ν) ∨ (¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0))} | p O}.Finite := by
    intro p h1 h2
    refine ((finite_iUnion h1).union ((finite_iUnion h2).union mem_of_iterate_smul_relation.2.2)).subset ?_
    rintro O ⟨⟨-, ⟨ν, h⟩ | ⟨ν, h⟩ | h⟩, hp⟩
    · exact Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩)
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩))
    · exact Or.inr (Or.inr h)
  have kf : ∀ (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)), ScaledLaurentMonomialData A 𝓛 → A.FG → IsFractionRing A E →
      {O ∈ 𝓛 | ¬ ∀ j, weighted_witt_matrix_condition (D j) O univ}.Finite := fun A 𝓛 c fg fr =>
    (finite_iUnion fun j => c.finite_exceptional_derivation_places fg fr (D j)).subset fun O hO => by
      obtain ⟨j, hj⟩ := not_forall.1 hO.2
      exact mem_iUnion.2 ⟨j, hO.1, hj⟩
  refine ⟨_, fun O hO => hO.1, fun f => h_loc_19335 _ (fun ν => (h_loc_14464 ν).fin f) fun ν => (h_loc_12512 ν).fin f,
    h_loc_19335 _ (fun ν => kf _ _ (h_loc_14464 ν) (hA ν).1 (transformed_component ν)) fun ν => kf _ _ (h_loc_12512 ν) (hB ν).1 (spec_sup_to_inverse ν), fun M g H => ?_⟩
  have one : ∀ (O : ValuationSubring E) (π : E), (∀ i, y i ∈ O) → g * π ^ (M - M ⌈/⌉ μ O) = g := fun O π h => by
    rw [mem_of_iterate_smul_relation.2.1 O h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
  have h_loc_22056 : ∀ O, DualDerivationBasis k O → ∀ π, siegel_uniformization_1 O π → EtaleSolution D O M (g * π ^ M) 1 := by
    intro O hO π hπ
    obtain ⟨ν, sub, -, dt⟩ := coordinate_transform O hO.2
    have e1 : (Matrix.of fun b i => D₂ ν b (z₂ ν i) / z₂ ν i).det = (∏ i, z₂ ν i)⁻¹ * eval_complexity_bound (D₂ ν) (z₂ ν) := by
      rw [eval_complexity_bound, ← Finset.prod_inv_distrib, ← Matrix.det_mul_row]
      exact congrArg _ (Matrix.ext fun b i => div_eq_inv_mul _ _)
    rw [e1, differential_span_of_derivation_stability F, map_mul, map_inv₀] at dt
    have e2 : O.valuation (eval_complexity_bound (D₂ ν) z * eval_complexity_bound D (z₂ ν)) = O.valuation (∏ i, z₂ ν i) := by
      rw [eq_inv_of_mul_eq_one_right dt, inv_inv]
    have spe_100 : eval_complexity_bound (D₂ ν) z * eval_complexity_bound D (z₂ ν) ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at dt; exact zero_ne_one dt
    have hq : g * eval_complexity_bound (D₂ ν) z ^ M ∈ O := by
      refine valuation_bound_of_derivation_stability o.dvd_of_locally_bounded_ratio F (h_loc_12512 ν) (D₂ ν) (fun b => ((hB ν).2.2.2.2 b).1) (left_ne_zero_of_mul spe_100) _ (fun O' h' u i h1 h2 => ?_) O sub
      have valuation_specialization_of_integral_generator := fun b => (h_loc_12512 ν).keep _ ((hB ν).2.2.2.2 b).1 O' h'
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inr (Or.inl ⟨ν, h'⟩)⟩ (u i) h2
      obtain ⟨bounded_complexity_of_uniform_implication, exists_subst_hom_preserving_constant⟩ := (h_loc_12512 ν).bounded_complexity_of_uniform_implication O' h'
      by_cases hy : ∀ i, y i ∈ O'
      · rw [one O' _ hy] at h3
        exact derivation_frame_base_change F _ O' valuation_specialization_of_integral_generator h3
      · obtain ⟨j, hj⟩ := not_forall.1 hy
        have h4 : O'.valuation (e ν) < 1 := by
          refine lt_of_le_of_ne ((O'.valuation_le_one_iff _).2 (exists_subst_hom_preserving_constant _ (hB ν).2.1)) fun h => hj ?_
          have h5 := (O'.valuation_le_one_iff _).2 (exists_subst_hom_preserving_constant _ ((hB ν).2.2.2.1 _ ⟨j, rfl⟩))
          rwa [map_mul, h, one_mul, O'.valuation_le_one_iff] at h5
        have abv_100 := ((o.finite_bound_of_analytic_condition k E F.fg (Fin P) z D F O' bounded_complexity_of_uniform_implication).2.1 u i _ _ _ h1 h2).1 h3
        rw [one_mul] at abv_100
        have quotient_valuation_subring := (o.dvd_of_frequently_pow_dvd k E F.fg (Fin P) O' u i h1).2.1
        exact valuation_bound_of_eval F _ O' u (u i) h2.1 h2.2.1.le (valuation_eval_complexity_le _ O' u (fun a b => valuation_specialization_of_integral_generator a _ (quotient_valuation_subring b)) i _ fun a => h2.2.2 _
          (tangent_1 O' bounded_complexity_of_uniform_implication _ (valuation_specialization_of_integral_generator a) (e ν) (hB ν).2.2.1 h4 (exists_subst_hom_preserving_constant _ ((hB ν).2.2.2.2 a).2) _ h2.2.1)) (Nat.sub_le _ _) abv_100
    rcases o.dvd_of_locally_bounded_ratio k E F.fg (Fin P) z D F O hO with h | ⟨u, i, h1, h2⟩
    · rcases M with _ | M
      · rw [pow_zero] at hq ⊢
        exact vanishing_of_opposite_linear_forms.2 ((O.valuation_le_one_iff _).2 hq)
      · exact etale_solution_succ h M _
    · obtain ⟨⟨D', F', -⟩, -⟩ := o.exists_homogeneous_of_bounded_polynomial k E F.fg (Fin P) u h1.1
      obtain ⟨-, quotient_valuation_subring, -, -, h3, -⟩ := o.dvd_of_frequently_pow_dvd k E F.fg (Fin P) O u i h1
      have h4 := (h3 D' F' (z₂ ν)).1
      rw [differential_span_of_derivation_stability F' D] at e2 spe_100
      have eventually_eq_of_equal_invariants : 0 < O.valuation (eval_complexity_bound D' (z₂ ν)) := O.valuation.pos_iff.2 (right_ne_zero_of_mul (right_ne_zero_of_mul spe_100))
      rw [← map_prod, ← e2, map_mul, map_mul, map_mul, ← mul_assoc, mul_comm, mul_le_mul_iff_left₀ eventually_eq_of_equal_invariants] at h4
      refine ⟨u, quotient_valuation_subring, ?_⟩
      have h5 := (O.valuation_le_one_iff _).2 hq
      rw [map_mul, map_pow] at h5 ⊢
      calc O.valuation g * O.valuation π ^ M ≤ O.valuation g * (O.valuation (eval_complexity_bound (D₂ ν) z) * O.valuation (eval_complexity_bound D u)) ^ M :=
            mul_le_mul' le_rfl (pow_le_pow_left' ((h2.2.2 π hπ.2.1).trans h4) M)
        _ = O.valuation g * O.valuation (eval_complexity_bound (D₂ ν) z) ^ M * O.valuation (eval_complexity_bound D u) ^ M := by rw [mul_pow, mul_assoc]
        _ ≤ 1 * O.valuation (eval_complexity_bound D u) ^ M := mul_le_mul' h5 le_rfl
  intro O hO π hπ
  by_cases hy : ∀ i, y i ∈ O
  · rw [one O π hy]
    obtain ⟨ν, sub⟩ := isa_101 O hO.2 (range_subset_iff.2 hy)
    obtain ⟨-, shi_101, F', hz⟩ := hA ν
    have e1 : eval_complexity_bound (D₁ ν) z * eval_complexity_bound D (z₁ ν) = 1 := by
      rw [← differential_span_of_derivation_stability F, eval_complexity_bound, ← Matrix.det_one (n := Fin P)]
      exact congrArg _ (Matrix.ext fun a b => by rw [Matrix.of_apply, F'.dual, Matrix.one_apply])
    have hq : g * eval_complexity_bound (D₁ ν) z ^ M ∈ O := by
      refine valuation_bound_of_derivation_stability o.dvd_of_locally_bounded_ratio F (h_loc_14464 ν) (D₁ ν) (fun b => (hz b).2.2) (left_ne_zero_of_mul_eq_one e1) _ (fun O' h' u i h1 h2 => ?_) O
        fun a ha => sub ha
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inl ⟨ν, h'⟩⟩ (u i) h2
      rw [one O' _ fun j => ((h_loc_14464 ν).bounded_complexity_of_uniform_implication O' h').2 _ (shi_101 ⟨j, rfl⟩)] at h3
      exact derivation_frame_base_change F _ O' (fun b => (h_loc_14464 ν).keep _ (hz b).2.2 O' h') h3
    refine ⟨z₁ ν, fun i => sub (hz i).1, ?_⟩
    have e2 : g = g * eval_complexity_bound (D₁ ν) z ^ M * eval_complexity_bound D (z₁ ν) ^ M := by rw [mul_assoc, ← mul_pow, e1, one_pow, mul_one]
    calc O.valuation g = O.valuation (g * eval_complexity_bound (D₁ ν) z ^ M) * O.valuation (eval_complexity_bound D (z₁ ν)) ^ M := by rw [← map_pow, ← map_mul, ← e2]
      _ ≤ _ := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
  · by_cases hμ : μ O = 0
    · have := h_loc_22056 O hO π hπ
      simpa [hμ] using this
    · rcases o.dvd_of_locally_bounded_ratio k E F.fg (Fin P) z D F O hO with h | h
      · rcases M with _ | M
        · simpa using h_loc_22056 O hO π hπ
        · exact etale_solution_succ h M _
      · exact H O ⟨h, Or.inr (Or.inr ⟨hy, hμ⟩)⟩ π hπ

end ProjectiveVarieties_1.K.extend_with_witnesses
