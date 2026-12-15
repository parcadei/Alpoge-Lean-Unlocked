import P.PolynomialExpressionBoundMapOfMonomial_M29592

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

theorem siegel_scale_bounds.over {t : Ω} {b : AbsoluteValueExtensionPoint L t} {V : ValuationSubring K} (h : siegel_scale_bounds b.1 V) : Over L Ω V := fun c => by
  apply h
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

theorem over_top : Over L Ω (⊤ : ValuationSubring K) := fun _ => ValuationSubring.mem_top _

theorem polynomial_family_relation.mul {S T : Finset F} (h : polynomial_family_relation S) (h' : polynomial_family_relation T) : polynomial_family_relation (S * T) :=
  let ⟨s, hs, h0⟩ := h
  let ⟨s', hs', h_loc_23187⟩ := h'
  ⟨s * s', Finset.mul_mem_mul hs hs', mul_ne_zero h0 h_loc_23187⟩

theorem polynomial_family_one : polynomial_family_relation (1 : Finset F) := ⟨1, Finset.one_mem_one, one_ne_zero⟩

theorem pair_one_admissible (u : F) : polynomial_family_relation ({1, u} : Finset F) := ⟨1, by simp, one_ne_zero⟩

theorem polynomial_family_relation.pow {S : Finset F} (h : polynomial_family_relation S) (n : ℕ) : polynomial_family_relation (S ^ n) := by
  induction n with
  | zero => simpa using polynomial_family_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem polynomial_family_relation.witt_filtration_finset_prod {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, polynomial_family_relation (S i)) : polynomial_family_relation (∏ i ∈ s, S i) :=
  Finset.prod_induction _ _ (fun _ _ => polynomial_family_relation.mul) polynomial_family_one h

theorem polynomial_family_relation.eval_ne_zero_iff_eventually {S : Finset F} (h : polynomial_family_relation S) : (fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, h0⟩

section Mem

variable {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {V : ValuationSubring K}
  {γ γ' : V.ValueGroup} {G G' : Set W} {w : W}

theorem smul_mem_of_valuation_le {c : K} {g : W} (hg : g ∈ G) (hc : V.valuation c ≤ γ) : c • g ∈ pow_mul_mem_of_span_mul_le V γ G :=
  AddSubgroup.subset_closure ⟨c, g, hg, hc, rfl⟩

theorem mem_unit_valuation_span {g : W} (hg : g ∈ G) : g ∈ pow_mul_mem_of_span_mul_le V 1 G := by
  simpa using smul_mem_of_valuation_le (V := V) (γ := 1) (c := 1) hg (by simp)

theorem valuation_span_le_1 {H : AddSubgroup W} (h : ∀ c : K, ∀ g ∈ G, V.valuation c ≤ γ → c • g ∈ H) : pow_mul_mem_of_span_mul_le V γ G ≤ H :=
  (AddSubgroup.closure_le _).mpr fun _ ⟨c, g, hg, hc, e⟩ => e ▸ h c g hg hc

theorem homogeneous_relation_mono (h : γ ≤ γ') (hG : G ⊆ G') : pow_mul_mem_of_span_mul_le V γ G ≤ pow_mul_mem_of_span_mul_le V γ' G' :=
  valuation_span_le_1 fun _ _ hg hc => smul_mem_of_valuation_le (hG hg) (hc.trans h)

theorem smul_mem_series_bound (a : K) (ha : V.valuation a * γ ≤ γ') (h : w ∈ pow_mul_mem_of_span_mul_le V γ G) : a • w ∈ pow_mul_mem_of_span_mul_le V γ' G :=
  valuation_span_le_1 (H := (pow_mul_mem_of_span_mul_le V γ' G).comap (DistribSMul.toAddMonoidHom W a)) (fun c g hg hc => by
    change a • c • g ∈ pow_mul_mem_of_span_mul_le V γ' G
    rw [smul_smul]
    exact smul_mem_of_valuation_le hg (by rw [map_mul]; exact (mul_le_mul' le_rfl hc).trans ha)) h

theorem homogeneous_relation_le_mul (hG : ∀ g ∈ G, g ∈ pow_mul_mem_of_span_mul_le V γ' G') : pow_mul_mem_of_span_mul_le V γ G ≤ pow_mul_mem_of_span_mul_le V (γ * γ') G' :=
  valuation_span_le_1 fun c g hg hc => smul_mem_series_bound c (mul_le_mul' hc le_rfl) (hG g hg)

theorem variable_pow_eq_sum_iff_map (f : W →ₗ[K] W') (h : w ∈ pow_mul_mem_of_span_mul_le V γ G) : f w ∈ pow_mul_mem_of_span_mul_le V γ (f '' G) :=
  valuation_span_le_1 (H := (pow_mul_mem_of_span_mul_le V γ (f '' G)).comap f.toAddMonoidHom) (fun c g hg hc => by
    change f (c • g) ∈ pow_mul_mem_of_span_mul_le V γ (f '' G)
    rw [map_smul]
    exact smul_mem_of_valuation_le ⟨g, hg, rfl⟩ hc) h

theorem exists_preimage_of_relation_mem (f : W →ₗ[K] W') {z : W'} (h : z ∈ pow_mul_mem_of_span_mul_le V γ (f '' G)) : ∃ w ∈ pow_mul_mem_of_span_mul_le V γ G, f w = z :=
  valuation_span_le_1 (H := (pow_mul_mem_of_span_mul_le V γ G).map f.toAddMonoidHom) (fun c _ hg hc => by
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨c • g, smul_mem_of_valuation_le hg hc, by simp⟩) h

theorem mem_span_of_valuation_tests (h : w ∈ pow_mul_mem_of_span_mul_le V γ G) : w ∈ Submodule.span K G :=
  valuation_span_le_1 (H := (Submodule.span K G).toAddSubgroup) (fun c _ hg _ => Submodule.smul_mem _ c (Submodule.subset_span hg)) h

theorem valuation_le_of_relation {S : Set K} {a : K} (hS : ∀ s ∈ S, V.valuation s ≤ γ') (h : a ∈ pow_mul_mem_of_span_mul_le V γ S) :
    V.valuation a ≤ γ * γ' := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    rw [smul_eq_mul, map_mul]
    exact mul_le_mul' hc (hS g hg)
  | zero => simp
  | add _ _ _ _ h h' => exact V.valuation.map_add_le h h'
  | neg _ _ h => rwa [Valuation.map_neg]

theorem valuation_base_change_of_order_one {G : Finset W} : w ∈ pow_mul_mem_of_span_mul_le V γ (G : Set W) ↔
    ∃ c : W → K, (∀ g ∈ G, V.valuation (c g) ≤ γ) ∧ w = ∑ g ∈ G, c g • g := by
  refine ⟨fun h => ?_, fun ⟨c, hc, e⟩ => e ▸ sum_mem fun g hg => smul_mem_of_valuation_le hg (hc g hg)⟩
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, g, hg, hc, rfl⟩ := h
    refine ⟨fun z => if z = g then c else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = g <;> simp [h, hc]
    · simp [ite_smul, Finset.mem_coe.mp hg]
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨c', hc', rfl⟩ := h'
    exact ⟨c + c', fun g hg => V.valuation.map_add_le (hc g hg) (hc' g hg), by
      simp [add_smul, Finset.sum_add_distrib]⟩
  | neg _ _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨-c, fun g hg => by simpa using hc g hg, by simp⟩

theorem mem_iff_mem_homogeneous_span {G : Finset W} : w ∈ exists_kernel_vector_or_bounded_multiplier G V ↔ w ∈ pow_mul_mem_of_span_mul_le V 1 (G : Set W) := by
  refine ⟨fun h => ?_, fun h => valuation_span_le_1 (H := (exists_kernel_vector_or_bounded_multiplier G V).toAddSubgroup) (fun c g hg hc => ?_) h⟩
  · induction h using Submodule.span_induction with
    | mem g hg => exact mem_unit_valuation_span hg
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul a _ _ h => exact smul_mem_series_bound (a : K) (by simp) h
  · exact (exists_kernel_vector_or_bounded_multiplier G V).smul_mem ⟨c, (V.valuation_le_one_iff c).mp hc⟩ (Submodule.subset_span hg)

theorem mul_mem_homogeneous_relation {A : Type} [CommRing A] [Algebra K A] {G G' : Set A} {a a' : A} (h : a ∈ pow_mul_mem_of_span_mul_le V γ G)
    (h' : a' ∈ pow_mul_mem_of_span_mul_le V γ' G') : a * a' ∈ pow_mul_mem_of_span_mul_le V (γ * γ') (G * G') := by
  refine valuation_span_le_1 (H := (pow_mul_mem_of_span_mul_le V (γ * γ') (G * G')).comap (AddMonoidHom.mulRight a')) (fun c g hg hc => ?_) h
  change c • g * a' ∈ pow_mul_mem_of_span_mul_le V (γ * γ') (G * G')
  rw [smul_mul_assoc]
  refine smul_mem_series_bound c (mul_le_mul' hc le_rfl) (homogeneous_relation_mono le_rfl ?_ (variable_pow_eq_sum_iff_map (LinearMap.mulLeft K g) h'))
  rintro _ ⟨g', hg', rfl⟩
  exact Set.mul_mem_mul hg hg'

end Mem

variable [Algebra F K]

theorem polynomial_family_relation.res_100 {S : Finset F} (h : polynomial_family_relation S) : (algebraMap F K ∘ fun s : S => (s : F)) ≠ 0 :=
  let ⟨s, hs, h0⟩ := h
  Function.ne_iff.mpr ⟨⟨s, hs⟩, by simpa using h0⟩

theorem interpolant_nil : interpolant_of_list K ([] : List F) = 0 := rfl

theorem interpolant_cons (u : F) (l : List F) : interpolant_of_list K (u :: l) = is_algebraic_of_mem_adjoin_1 K {1, u} + interpolant_of_list K l := rfl

theorem interpolant_append (l l' : List F) : interpolant_of_list K (l ++ l') = interpolant_of_list K l + interpolant_of_list K l' := by simp [interpolant_of_list]

theorem mono_add {σ : Type} [Fintype σ] (M : σ → is_metric_interpolant K) (α β : σ →₀ ℕ) : mono M (α + β) = mono M α + mono M β := by
  simp [mono, add_smul, Finset.sum_add_distrib]

theorem mono_single_one {σ : Type} [Fintype σ] (M : σ → is_metric_interpolant K) (i : σ) : mono M (Finsupp.single i 1) = M i := by
  simp [mono, Finsupp.single_apply, ite_smul]

theorem mono_add_const {σ : Type} [Fintype σ] (M : σ → is_metric_interpolant K) (E : is_metric_interpolant K) (α : σ →₀ ℕ) :
    mono (fun i => M i + E) α = mono M α + ((∑ i, α i : ℕ) : ℚ) • E := by
  simp [mono, Finset.sum_add_distrib, Finset.sum_smul]

variable {t : Ω} {x : K} {B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ}

theorem effective_form_bound_nonneg (hB : SymmetricIntersectionLaws L t x B) {S : Finset F} (h : polynomial_family_relation S) {D : is_metric_interpolant K} (hD : EffectiveForm_1 L Ω D) : 0 ≤ B (is_algebraic_of_mem_adjoin_1 K S) D := by
  obtain ⟨T, -, e⟩ := transport_mem_compact_chart (h.res_100 (K := K))
  rw [is_algebraic_of_mem_adjoin_1, e]
  exact hB.valued_matrix_criterion_1 T D hD

variable [IsAlgClosed K]

theorem valuation_sup_eq {S : Finset F} (h : polynomial_family_relation S) (V : ValuationSubring K) :
    hom_100 (is_algebraic_of_mem_adjoin_1 K S) V = S.sup fun s => V.valuation (algebraMap F K s) := by
  rw [is_algebraic_of_mem_adjoin_1, valuation_bound_eq_sup h.res_100]
  exact Finset.sup_attach S fun s => V.valuation (algebraMap F K s)

theorem matrix_lift_vanishing_bound {S : Finset F} (h : polynomial_family_relation S) (V : ValuationSubring K) {s : F} (hs : s ∈ S) :
    V.valuation (algebraMap F K s) ≤ hom_100 (is_algebraic_of_mem_adjoin_1 K S) V :=
  valuation_sup_eq h V ▸ Finset.le_sup (f := fun s => V.valuation (algebraMap F K s)) hs

theorem exists_valuation_maximizer {S : Finset F} (h : polynomial_family_relation S) (V : ValuationSubring K) :
    ∃ s ∈ S, V.valuation (algebraMap F K s) = hom_100 (is_algebraic_of_mem_adjoin_1 K S) V := by
  obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup S ⟨_, h.choose_spec.1⟩ fun s => V.valuation (algebraMap F K s)
  exact ⟨s, hs, by rw [valuation_sup_eq h, e]⟩

theorem pair_valuation_eq_max (u : F) (V : ValuationSubring K) : hom_100 (is_algebraic_of_mem_adjoin_1 K {1, u}) V = max 1 (V.valuation (algebraMap F K u)) := by
  simp [valuation_sup_eq (pair_one_admissible u)]

theorem vanishing_bound_eq_valuation (t : Ω) (V : ValuationSubring K) : hom_100 (exi_113 K t) V = max 1 (V.valuation (algebraMap Ω K t)) := by
  rw [exi_113, valuation_bound_eq_sup (Function.ne_iff.mpr ⟨0, by simp⟩)]
  simp [Fin.univ_succ]

theorem vanishing_bound_lift_one (V : ValuationSubring K) : hom_100 (is_algebraic_of_mem_adjoin_1 K (1 : Finset F)) V = 1 := by
  obtain ⟨s, hs, e⟩ := exists_valuation_maximizer (K := K) (polynomial_family_one (F := F)) V
  rw [← e, Finset.mem_one.mp hs]; simp

theorem vanishing_bound_mul {S T : Finset F} (h : polynomial_family_relation S) (h' : polynomial_family_relation T) (V : ValuationSubring K) :
    hom_100 (is_algebraic_of_mem_adjoin_1 K (S * T)) V = hom_100 (is_algebraic_of_mem_adjoin_1 K S) V * hom_100 (is_algebraic_of_mem_adjoin_1 K T) V := by
  apply le_antisymm
  · obtain ⟨s, hs, e⟩ := exists_valuation_maximizer (K := K) (h.mul h') V
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hs
    rw [← e, map_mul, map_mul]
    exact mul_le_mul' (matrix_lift_vanishing_bound h V ha) (matrix_lift_vanishing_bound h' V hb)
  · obtain ⟨a, ha, e⟩ := exists_valuation_maximizer (K := K) h V
    obtain ⟨b, hb, e'⟩ := exists_valuation_maximizer (K := K) h' V
    rw [← e, ← e', ← map_mul, ← map_mul]
    exact matrix_lift_vanishing_bound (h.mul h') V (Finset.mul_mem_mul ha hb)

theorem vanishing_bound_pow {S : Finset F} (h : polynomial_family_relation S) (n : ℕ) (V : ValuationSubring K) :
    hom_100 (is_algebraic_of_mem_adjoin_1 K (S ^ n)) V = hom_100 (is_algebraic_of_mem_adjoin_1 K S) V ^ n := by
  induction n with
  | zero => simp [vanishing_bound_lift_one]
  | succ n ih => rw [pow_succ, vanishing_bound_mul (h.pow n) h, ih, pow_succ]

theorem vanishing_bound_prod {ι : Type} (s : Finset ι) {S : ι → Finset F} (h : ∀ i ∈ s, polynomial_family_relation (S i)) (V : ValuationSubring K) :
    hom_100 (is_algebraic_of_mem_adjoin_1 K (∏ i ∈ s, S i)) V = ∏ i ∈ s, hom_100 (is_algebraic_of_mem_adjoin_1 K (S i)) V := by
  induction s using Finset.induction_on with
  | empty => simp [vanishing_bound_lift_one]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, polynomial_family_relation (S j) := fun j hj => h j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.prod_insert hi, vanishing_bound_mul (h i (by simp)) (polynomial_family_relation.witt_filtration_finset_prod s h'), ih h']

theorem lift_monomial_product {J : Type} [Fintype J] {S : J → Finset F} (h : ∀ j, polynomial_family_relation (S j)) (α : J →₀ ℕ) :
    SamePowerClasses L Ω (mono (fun j => is_algebraic_of_mem_adjoin_1 K (S j)) α) (is_algebraic_of_mem_adjoin_1 K (∏ j, S j ^ α j)) := fun V _ => by
  rw [homogeneous_bound_prod_pow, vanishing_bound_prod _ fun j _ => (h j).pow _]
  exact Finset.prod_congr rfl fun j _ => (vanishing_bound_pow (h j) _ V).symm

theorem effective_form_of_polynomial_relation {S : Finset F} (h : polynomial_family_relation S) : EffectiveForm_1 L Ω (is_algebraic_of_mem_adjoin_1 K S) :=
  let ⟨s, hs, h0⟩ := h
  vanishing_iff_exists_bounded_section.mpr ⟨algebraMap F K s, by simpa using h0, fun V _ => matrix_lift_vanishing_bound h V hs⟩

theorem interpolant_passes (l : List F) : ∃ S : Finset F, polynomial_family_relation S ∧ SamePowerClasses L Ω (interpolant_of_list K l) (is_algebraic_of_mem_adjoin_1 K S) := by
  induction l with
  | nil => exact ⟨1, polynomial_family_one, fun V _ => by rw [interpolant_nil, vanishing_bound_zero, vanishing_bound_lift_one]⟩
  | cons u l ih =>
    obtain ⟨S, h, e⟩ := ih
    exact ⟨{1, u} * S, (pair_one_admissible u).mul h, fun V hV => by rw [interpolant_cons, vanishing_bound_add, vanishing_bound_mul (pair_one_admissible u) h, e V hV]⟩

omit [IsAlgClosed K] in
theorem matrix_abs_value.congr {N N' : is_metric_interpolant K} (h : matrix_abs_value L Ω F N) (e : SamePowerClasses L Ω N' N) : matrix_abs_value L Ω F N' :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨S, T, a, b, fun V hV => (e V hV).trans (c V hV)⟩

theorem absval_matrix_of_finite_lift {S : Finset F} (h : polynomial_family_relation S) : matrix_abs_value L Ω F (is_algebraic_of_mem_adjoin_1 K S) :=
  ⟨S, 1, h, polynomial_family_one, fun V _ => by rw [vanishing_bound_sub, vanishing_bound_lift_one, div_one]⟩

omit [IsAlgClosed K] in
theorem matrix_absolute_zero : matrix_abs_value L Ω F (0 : is_metric_interpolant K) := ⟨1, 1, polynomial_family_one, polynomial_family_one, fun V _ => by rw [sub_self]⟩

theorem matrix_abs_value.add {N N' : is_metric_interpolant K} (h : matrix_abs_value L Ω F N) (h' : matrix_abs_value L Ω F N') : matrix_abs_value L Ω F (N + N') :=
  let ⟨S, T, a, b, c⟩ := h
  let ⟨S', T', a', b', c'⟩ := h'
  ⟨S * S', T * T', a.mul a', b.mul b', fun V hV => by
    rw [vanishing_bound_add, c V hV, c' V hV, vanishing_bound_sub, vanishing_bound_sub, vanishing_bound_sub, vanishing_bound_mul a a', vanishing_bound_mul b b', div_mul_div_comm]⟩

theorem matrix_abs_value.exi_106 {N : is_metric_interpolant K} (h : matrix_abs_value L Ω F N) : matrix_abs_value L Ω F (-N) :=
  let ⟨S, T, a, b, c⟩ := h
  ⟨T, S, b, a, fun V hV => by rw [vanishing_bound_neg, c V hV, vanishing_bound_sub, vanishing_bound_sub, inv_div]⟩

theorem matrix_abs_value.fg_adjoin_and_is_transcendence_basis {N N' : is_metric_interpolant K} (h : matrix_abs_value L Ω F N) (h' : matrix_abs_value L Ω F N') : matrix_abs_value L Ω F (N - N') := by
  simpa only [sub_eq_add_neg] using h.add h'.exi_106

theorem matrix_abs_value.local_data_add_nsmul {N : is_metric_interpolant K} (h : matrix_abs_value L Ω F N) (n : ℕ) : matrix_abs_value L Ω F ((n : ℚ) • N) := by
  induction n with
  | zero => simpa using matrix_absolute_zero
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h

theorem matrix_abs_value.mono {σ : Type} [Fintype σ] {M : σ → is_metric_interpolant K} (h : ∀ i, matrix_abs_value L Ω F (M i)) (α : σ →₀ ℕ) :
    matrix_abs_value L Ω F (mono M α) :=
  Finset.sum_induction _ _ (fun _ _ => matrix_abs_value.add) matrix_absolute_zero fun i _ => (h i).local_data_add_nsmul _

theorem interpolant_matrix_bound (l : List F) : matrix_abs_value L Ω F (interpolant_of_list K l) :=
  let ⟨_, h, e⟩ := interpolant_passes (L := L) (Ω := Ω) (K := K) l
  (absval_matrix_of_finite_lift h).congr e

theorem interpolant_effective (l : List F) : EffectiveForm_1 L Ω (interpolant_of_list K l) :=
  let ⟨_, h, e⟩ := interpolant_passes (L := L) (Ω := Ω) (K := K) l
  e.polynomial_expression_bound_map_of_monomials.effective_form_of_parameter_identities (effective_form_of_polynomial_relation h)

variable [Algebra Ω F] [IsScalarTower Ω F K] {y : F}

omit [IsAlgClosed K] in
theorem singleton_relation_of_trivial_reduction (hx : TrivialPolynomialReduction Ω x) (hy : algebraMap F K y = x) : four_term_relation Ω [y] := fun u hu c e => by
  rw [List.mem_singleton.mp hu] at e
  apply hx.trans
  rw [← hy, e, ← IsScalarTower.algebraMap_apply]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed K] in
theorem flag_rank_pos [IsCurveFunctionField Ω F] (hc : Bou_101) (hx : TrivialPolynomialReduction Ω x) (hy : algebraMap F K y = x) :
    (1 : ℝ) ≤ finrank Ω⟮y⟯ F := by
  have := (hc.divisor_degree_1 Ω F y (singleton_relation_of_trivial_reduction hx hy y (by simp))).1
  exact_mod_cast Module.finrank_pos

omit [IsAlgClosed K] in
theorem closed_pullback (N : is_metric_interpolant K) : Closed_1 Ω (exists_branched_fibers_and_pullback F N) := fun V =>
  ⟨by simp [exists_branched_fibers_and_pullback], fun a ha b hb => by simpa [exists_branched_fibers_and_pullback] using V.valuation.map_add_le ha hb, fun c hc a ha => by
    simp only [exists_branched_fibers_and_pullback, Set.mem_setOf_eq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hc)).trans ha⟩

omit [IsScalarTower Ω F K] in
theorem stable_constant_adjoin_family (N : is_metric_interpolant K) : LocalDivisorSpaces L Ω F (fun D => exists_branched_fibers_and_pullback F (N + D)) fun _ : Unit => N where
  sta_101 D D' h V hV := by simp only [exists_branched_fibers_and_pullback, vanishing_bound_add, h V hV]
  down D u V φ h h' := by
    simp only [exists_branched_fibers_and_pullback, Set.mem_setOf_eq, ← add_assoc, vanishing_bound_add (N + D), pair_valuation_eq_max, smul_eq_mul, map_mul] at h h' ⊢
    rcases le_total (V.valuation (algebraMap F K u)) 1 with hu | hu
    · rwa [max_eq_left hu, mul_one] at h
    · rw [max_eq_right hu, mul_comm] at h'
      exact le_of_mul_le_mul_right h' (zero_lt_one.trans_le hu)
  up D u V φ h ψ h' := by
    simp only [exists_branched_fibers_and_pullback, Set.mem_setOf_eq, ← add_assoc, vanishing_bound_add (N + D), pair_valuation_eq_max, smul_eq_mul, map_add] at h h' ⊢
    refine V.valuation.map_add_le (h.trans (le_mul_of_one_le_right' (le_max_left _ _))) ?_
    rw [map_mul, map_mul, mul_comm]
    exact mul_le_mul' h' (le_max_right _ _)
  eventually_filtration_succ_eq := ⟨inferInstance, fun _ => LinearMap.id, fun _ _ _ _ h => ⟨fun h => h (), fun _ _ => h⟩⟩

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
