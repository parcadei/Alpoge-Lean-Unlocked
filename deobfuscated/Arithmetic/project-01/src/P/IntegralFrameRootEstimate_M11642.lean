module
public import P.DedekindFieldCondition_M12422
public import P.MatrixPeriodPoint_M13652
public import P.DifferentiableThetaValue_M59562
public import P.ContinuousMatrixSpec_M50149

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace AbelianVariety_1

variable {F : Type} [Field F] (A : AbelianVariety_1 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.poi_100 σ)

private lemma section_value_restrict_1 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    sectionValue_1 P U' (Y.presheaf.map (homOfLE hle).op s) = sectionValue_1 P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  unfold sectionValue_1
  simp only [h, h', ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma section_value_mul {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    sectionValue_1 P U (s * s') = sectionValue_1 P U s * sectionValue_1 P U s' := by
  unfold sectionValue_1
  split_ifs <;> simp

private lemma section_value_add_1 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    sectionValue_1 P U (s + s') = sectionValue_1 P U s + sectionValue_1 P U s' := by
  unfold sectionValue_1
  split_ifs <;> simp

private lemma section_value_zero {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) : sectionValue_1 P U 0 = 0 := by
  unfold sectionValue_1
  split_ifs <;> simp

private lemma nonempty_inf_opens (U U' : A.toOver.left.Opens) [hU : Nonempty U] [hU' : Nonempty U'] :
    Nonempty (U ⊓ U' : A.toOver.left.Opens) := by
  obtain ⟨x, -, hx, hx'⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := A.toOver.left))
    U U' U.isOpen U'.isOpen ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hU'.some.1, trivial, hU'.some.2⟩
  exact ⟨⟨x, hx, hx'⟩⟩

private lemma coordinate_pullback_mul {f f' : A.coordinate_field_of_two_families} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.is_coordinate_pullback ψ f h V) (hf' : A.is_coordinate_pullback ψ f' h' V) :
    A.is_coordinate_pullback ψ (f * f') (fun z => h z * h' z) V := by
  obtain ⟨U, hU, s, hs, wed_100⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.nonempty_inf_opens U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s *
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_mul, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(wed_100 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z * h' z = _
    rw [section_value_mul, section_value_restrict_1 _ _ _ hle, section_value_restrict_1 _ _ _ hle, (wed_100 z hz).2,
      (hv' z hz).2]

private lemma coordinate_pullback_add {f f' : A.coordinate_field_of_two_families} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.is_coordinate_pullback ψ f h V) (hf' : A.is_coordinate_pullback ψ f' h' V) :
    A.is_coordinate_pullback ψ (f + f') (fun z => h z + h' z) V := by
  obtain ⟨U, hU, s, hs, wed_100⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.nonempty_inf_opens U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s +
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_add, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(wed_100 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z + h' z = _
    rw [section_value_add_1, section_value_restrict_1 _ _ _ hle, section_value_restrict_1 _ _ _ hle, (wed_100 z hz).2,
      (hv' z hz).2]

private lemma section_value_base_scalar (P : Spec (.of ℂ) ⟶ A.toOver.left)
    (hP : P ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ)) (a : F) :
    sectionValue_1 P ⊤ (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)) = σ a := by
  have ht : ⊤ ≤ P ⁻¹ᵁ ⊤ := by simp
  unfold sectionValue_1
  simp only [ht, ↓reduceDIte]
  have e : P.appLE ⊤ ⊤ ht = P.appTop := P.appLE_eq_app
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫ P.appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = CommRingCat.ofHom σ := by
    rw [← Category.assoc A.toOver.hom.appTop, ← Scheme.Hom.comp_appTop, hP,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [e]
  have := congrArg (fun φ => φ.hom a) key
  simpa using this

private lemma coordinate_pullback_of_constant_embedding (a : F) (V : Set (Fin n → ℂ)) :
    A.is_coordinate_pullback ψ (algebraMap F A.coordinate_field_of_two_families a) (fun _ => σ a) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a), rfl,
    fun z _ => ⟨le_top, ?_⟩⟩
  exact (A.section_value_base_scalar _ (Over.w (Additive.toMul (ψ z))) a).symm

private lemma is_coordinate_pullback.integral_frame_root_estimate {h : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.is_coordinate_pullback ψ 0 h V) : ∀ z ∈ V, h z = 0 := by
  obtain ⟨U, hU, s, hs, wed_100⟩ := hf
  have hs0 : s = 0 := A.toOver.left.germToFunctionField_injective U (by rw [hs, map_zero])
  intro z hz
  rw [(wed_100 z hz).2, hs0, section_value_zero]

end AbelianVariety_1

section Combination

variable {F : Type} [Field F] (A : AbelianVariety_1 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.poi_100 σ) {L : Type} [Field L] [Algebra F L] (i : L →+* ℂ) {d : ℕ}
  (b : Module.Basis (Fin d) F L) (V : Set (Fin n → ℂ))

private def complex_chart_condition (φ : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (f : Fin d → A.coordinate_field_of_two_families) (h : Fin d → (Fin n → ℂ) → ℂ),
    (∀ l, A.is_coordinate_pullback ψ (f l) (h l) V) ∧ ∀ z ∈ V, φ z = ∑ l, i (b l) * h l z

variable {A ψ i b V}

private lemma complex_chart_condition.congr {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : complex_chart_condition A ψ i b V φ) (he : ∀ z ∈ V, φ z = φ' z) :
    complex_chart_condition A ψ i b V φ' := by
  obtain ⟨f, h, hf, hφ⟩ := hφ
  exact ⟨f, h, hf, fun z hz => (he z hz).symm.trans (hφ z hz)⟩

private lemma coordinate_pullback_const_mul (hσ : i.comp (algebraMap F L) = σ) {f : A.coordinate_field_of_two_families}
    {h : (Fin n → ℂ) → ℂ} (hf : A.is_coordinate_pullback ψ f h V) (a : L) :
    complex_chart_condition A ψ i b V fun z => i a * h z := by
  refine ⟨fun l => algebraMap F _ (b.repr a l) * f, fun l z => σ (b.repr a l) * h z,
    fun l => A.coordinate_pullback_mul ψ (A.coordinate_pullback_of_constant_embedding ψ _ V) hf, fun z _ => ?_⟩
  dsimp only
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, map_mul, ← hσ, RingHom.comp_apply]
  ring

private lemma complex_chart_condition.add {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : complex_chart_condition A ψ i b V φ) (hφ' : complex_chart_condition A ψ i b V φ') :
    complex_chart_condition A ψ i b V fun z => φ z + φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', lie_bracket_eq_zero_of_ne⟩ := hφ'
  refine ⟨fun l => f l + f' l, fun l z => h l z + h' l z,
    fun l => A.coordinate_pullback_add ψ (hf l) (hf' l), fun z hz => ?_⟩
  dsimp only
  rw [he z hz, lie_bracket_eq_zero_of_ne z hz, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma coordinate_representation_zero : complex_chart_condition A ψ i b V fun _ => 0 := by
  have h0 := A.coordinate_pullback_of_constant_embedding ψ (0 : F) V
  rw [map_zero, map_zero] at h0
  exact ⟨fun _ => 0, fun _ _ => 0, fun _ => h0, fun z _ => by simp⟩

private lemma section_condition_finset_sum {ι : Type} (s : Finset ι) {φ : ι → (Fin n → ℂ) → ℂ}
    (hφ : ∀ k ∈ s, complex_chart_condition A ψ i b V (φ k)) :
    complex_chart_condition A ψ i b V fun z => ∑ k ∈ s, φ k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coordinate_representation_zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hφ k (Finset.mem_insert_of_mem hk))

private lemma complex_chart_condition.mul (hσ : i.comp (algebraMap F L) = σ)
    {φ φ' : (Fin n → ℂ) → ℂ} (hφ : complex_chart_condition A ψ i b V φ)
    (hφ' : complex_chart_condition A ψ i b V φ') :
    complex_chart_condition A ψ i b V fun z => φ z * φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', lie_bracket_eq_zero_of_ne⟩ := hφ'
  have hs : complex_chart_condition A ψ i b V
      fun z => ∑ l, ∑ l', i (b l * b l') * (h l z * h' l' z) :=
    section_condition_finset_sum _ fun l _ => section_condition_finset_sum _ fun l' _ =>
      coordinate_pullback_const_mul hσ (A.coordinate_pullback_mul ψ (hf l) (hf' l')) _
  refine hs.congr fun z hz => ?_
  rw [he z hz, lie_bracket_eq_zero_of_ne z hz, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by rw [map_mul]; ring

private lemma coordinate_condition_of_pullback (hσ : i.comp (algebraMap F L) = σ)
    {f : A.coordinate_field_of_two_families} {h : (Fin n → ℂ) → ℂ} (hf : A.is_coordinate_pullback ψ f h V) :
    complex_chart_condition A ψ i b V h :=
  (coordinate_pullback_const_mul hσ hf 1).congr fun z _ => by simp

private lemma coordinate_representation_const (hσ : i.comp (algebraMap F L) = σ) (a : L) :
    complex_chart_condition A ψ i b V fun _ => i a := by
  have h1 := A.coordinate_pullback_of_constant_embedding ψ (1 : F) V
  rw [map_one, map_one] at h1
  exact (coordinate_pullback_const_mul hσ h1 a).congr fun z _ => by simp

private lemma coordinate_representation_eval (hσ : i.comp (algebraMap F L) = σ) {ι : Type}
    {r : ι → (Fin n → ℂ) → ℂ} (hr : ∀ c, complex_chart_condition A ψ i b V (r c))
    (Q : MvPolynomial ι L) :
    complex_chart_condition A ψ i b V fun z => eval₂ i (fun c => r c z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using coordinate_representation_const hσ a
  | add p q hp hq => simpa [eval₂_add] using hp.add hq
  | mul_X p c hp => simpa [eval₂_mul] using hp.mul hσ (hr c)

end Combination

section Theta

variable {g M : ℕ}

private lemma eval_theta_hom_apply {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => the_102 M τ z c) P z =
      eval₂ i (fun c => the_102 M τ z c) P := by
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => the_102 M τ z c) P
  exact h

private lemma mem_theta_ideal_iff {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Der_100 g M) L) :
    P ∈ period_relation_ideal L i τ M ↔ ∀ z, eval₂ i (fun c => the_102 M τ z c) P = 0 := by
  rw [period_relation_ideal, RingHom.mem_ker, funext_iff]
  simp only [eval_theta_hom_apply, Pi.zero_apply]

private lemma differentiable_polynomial_eval {ι L : Type} [Field L] (i : L →+* ℂ) {r : ι → ℂ → ℂ}
    (hr : ∀ c, Differentiable ℂ (r c)) (Q : MvPolynomial ι L) :
    Differentiable ℂ fun t => eval₂ i (fun c => r c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact differentiable_const (i a)
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hr c)

private lemma local_vanishing_of_theta_relation (h_loc_17868 : dedekind_extension_condition_8) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (Q : MvPolynomial (Der_100 g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V) {z₀ : Fin g → ℂ}
    (hz₀ : z₀ ∈ V) (h0 : ∀ z ∈ V, eval₂ i (fun c => the_102 M τ z c) Q = 0)
    (w : Fin g → ℂ) : eval₂ i (fun c => the_102 M τ w c) Q = 0 := by
  set φ : ℂ → ℂ := fun t => eval₂ i (fun c => the_102 M τ (z₀ + t • (w - z₀)) c) Q
  have hφ : Differentiable ℂ φ :=
    differentiable_polynomial_eval i (fun c => h_loc_17868 g M τ hτ c z₀ (w - z₀)) Q
  have h_loc_13764 : Filter.Tendsto (fun t : ℂ => z₀ + t • (w - z₀)) (nhds 0) (nhds z₀) := by
    have hc : Continuous fun t : ℂ => z₀ + t • (w - z₀) := by fun_prop
    simpa using hc.tendsto 0
  have exi_115 : φ =ᶠ[nhds 0] 0 :=
    (h_loc_13764.eventually (hV.mem_nhds hz₀)).mono fun t ht => h0 _ ht
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hφ.analyticAt t
  have hon := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) exi_115 (Set.mem_univ 1)
  simpa [φ] using hon

private lemma eval_homogeneous_mul_1 {ι L : Type} [Field L] (i : L →+* ℂ)
    {Q : MvPolynomial ι L} {e : ℕ} (hQ : Q.IsHomogeneous e) (a : ℂ) (x : ι → ℂ) :
    eval₂ i (fun c => a * x c) Q = a ^ e * eval₂ i x Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ c ∈ m.support, m c = e := by
    have := hQ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl fun c _ => mul_pow a (x c) (m c), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private lemma theta_value_eq_one_1 (hg : g = 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : Der_100 g M) : the_102 M τ z c = 1 := by
  subst hg
  simp [the_102, dotProduct, tsum_fintype]

end Theta

private lemma exists_independent_support_decomposition {ι L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (Q : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L c) ∧
      (∀ k α, (Q k).coeff α ≠ 0 → P.coeff α ≠ 0) ∧ P = ∑ k, C (c k) * map i (Q k) := by
  classical
  let _ := i.toAlgebra
  set W : Submodule L ℂ := Submodule.span L ((fun α => P.coeff α) '' (↑P.support : Set (ι →₀ ℕ)))
  have : FiniteDimensional L W :=
    FiniteDimensional.span_of_finite L (P.support.finite_toSet.image _)
  have hmem : ∀ α, P.coeff α ∈ W := by
    intro α
    by_cases h : P.coeff α = 0
    · rw [h]; exact W.zero_mem
    · exact Submodule.subset_span ⟨α, by simpa [mem_support_iff] using h, rfl⟩
  set c := Module.finBasis L W
  set κ : (ι →₀ ℕ) → Fin (Module.finrank L W) → L := fun α => c.repr ⟨P.coeff α, hmem α⟩
  have hκ : ∀ α k, κ α k ≠ 0 → P.coeff α ≠ 0 := by
    intro α k h hc
    apply h
    have h0 : (⟨P.coeff α, hmem α⟩ : W) = 0 := Subtype.ext hc
    simp [κ, h0]
  set Q : Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun k => ∑ α ∈ P.support, monomial α (κ α k)
  have hQ : ∀ k β, (Q k).coeff β = κ β k := by
    intro k β
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hκ β k (Ne.symm h'))
  refine ⟨Module.finrank L W, fun k => c k, Q, ?_, ?_, ?_⟩
  · exact c.linearIndependent.map' W.subtype W.ker_subtype
  · intro k α h
    rw [hQ] at h
    exact hκ α k h
  · ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map]
    have hs := congrArg Subtype.val (c.sum_repr ⟨P.coeff α, hmem α⟩)
    rw [Submodule.coe_sum] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm, hQ]

private lemma coordinate_descent_of_basis {F L : Type} [Field F] [Field L] [Algebra F L]
    (i : L →+* ℂ) {σ : F →+* ℂ} (hσ : i.comp (algebraMap F L) = σ) {d m : ℕ}
    (b : Module.Basis (Fin d) F L) {c : Fin m → ℂ}
    (hc : letI := i.toAlgebra; LinearIndependent L c) :
    letI := σ.toAlgebra; LinearIndependent F fun p : Fin d × Fin m => i (b p.1) * c p.2 := by
  let _ := i.toAlgebra
  let _ := σ.toAlgebra
  have : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [RingHom.algebraMap_toAlgebra, ← hσ, RingHom.comp_apply]
  have h := linearIndependent_smul b.linearIndependent hc
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h

private lemma AbelianVariety_1.is_coordinate_pullback.mono {F : Type} [Field F] {A : AbelianVariety_1 F}
    {σ : F →+* ℂ} {n : ℕ} {ψ : (Fin n → ℂ) → A.poi_100 σ} {f : A.coordinate_field_of_two_families}
    {h : (Fin n → ℂ) → ℂ} {V W : Set (Fin n → ℂ)} (hf : A.is_coordinate_pullback ψ f h V) (hW : W ⊆ V) :
    A.is_coordinate_pullback ψ f h W := by
  obtain ⟨U, hU, s, hs, wed_100⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => wed_100 z (hW hz)⟩

private lemma exists_common_open_refinement {ι E : Type} [TopologicalSpace E] [Finite ι]
    (D : ι → Set E → Prop) (hmono : ∀ c V W, W ⊆ V → D c V → D c W)
    (hex : ∀ c V₀, IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ D c V)
    {V₀ : Set E} (h_ne_zero_1096 : IsOpen V₀) (eva_108 : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c, D c V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c ∈ s, D c V by
    obtain ⟨V, h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨V, h1, h2, h3, fun c => h4 c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨V₀, subset_rfl, h_ne_zero_1096, eva_108, by simp⟩
  | insert a s ha ih =>
    obtain ⟨V, hV, hVo, h_ne_zero_681, hD⟩ := ih
    obtain ⟨W, hW, h_loc_22970, h_loc_8593, h_loc_21159⟩ := hex a V hVo h_ne_zero_681
    refine ⟨W, hW.trans hV, h_loc_22970, h_loc_8593, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact h_loc_21159
    · exact hmono c V W hW (hD c hc)

private lemma coordinate_pullback_basis_extension {F : Type} [Field F] {A : AbelianVariety_1 F} {σ : F →+* ℂ}
    {ψ : (Fin A.dim → ℂ) → A.poi_100 σ} {L : Type} [Field L] [Algebra F L] {i : L →+* ℂ}
    (hσ : i.comp (algebraMap F L) = σ) {d : ℕ} {b : Module.Basis (Fin d) F L} {M : ℕ}
    (hM : 0 < M) {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ} (h_mem_2487 : Siegel_1 Ω)
    (h_loc_17868 : dedekind_extension_condition_8)
    (hdisj : ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.coordinate_field_of_two_families)
      (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) → (∀ k, A.is_coordinate_pullback ψ (f k) (h k) V) →
      (∀ z ∈ V, ∑ k, c k * h k z = 0) → ∀ k, f k = 0)
    {V : Set (Fin A.dim → ℂ)} (hVo : IsOpen V) (h_ne_zero_681 : V.Nonempty)
    (hr : ∀ c, complex_chart_condition A ψ i b V fun z => theta_coordinate_of_period_matrix hM Ω c z)
    {P : MvPolynomial (Der_100 A.dim M) ℂ} (hP : P ∈ period_relation_ideal ℂ (RingHom.id ℂ) Ω M)
    (w : (Fin A.dim → ℂ) → ℂ) (hw : ∀ z ∈ V, w z ≠ 0)
    (eval_weighted_homogeneous_smul_1 : ∀ Q : MvPolynomial (Der_100 A.dim M) L, (∀ α, Q.coeff α ≠ 0 → P.coeff α ≠ 0) →
      ∀ z ∈ V, eval₂ i (fun c => the_102 M Ω z c) Q =
        w z * eval₂ i (fun c => theta_coordinate_of_period_matrix hM Ω c z) Q) :
    P ∈ Ideal.map (MvPolynomial.map i) (period_relation_ideal L i Ω M) := by
  obtain ⟨m, c, Q, hc, hsupp, h_loc_19951⟩ := exists_independent_support_decomposition i P
  have h_loc_22623 : ∀ k, complex_chart_condition A ψ i b V
      fun z => eval₂ i (fun c => theta_coordinate_of_period_matrix hM Ω c z) (Q k) :=
    fun k => coordinate_representation_eval hσ hr (Q k)
  choose G H hGH h_mem_1351 using h_loc_22623
  have h_mem_1351 : ∀ k, ∀ z ∈ V, eval₂ i (fun c => theta_coordinate_of_period_matrix hM Ω c z) (Q k) =
      ∑ l, i (b l) * H k l z := h_mem_1351
  have hrel : ∀ z, ∑ k, c k * eval₂ i (fun c => the_102 M Ω z c) (Q k) = 0 := by
    intro z
    have h := (mem_theta_ideal_iff _ _ _).1 hP z
    rw [h_loc_19951] at h
    simpa [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map] using h
  have hsum : ∀ z ∈ V, ∑ p : Fin d × Fin m, i (b p.1) * c p.2 * H p.2 p.1 z = 0 := by
    intro z hz
    have h1 : ∑ k, c k * (w z * ∑ l, i (b l) * H k l z) = 0 := by
      rw [← hrel z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_weighted_homogeneous_smul_1 (Q k) (hsupp k) z hz, h_mem_1351 k z hz]
    have h2 : w z * ∑ k, c k * ∑ l, i (b l) * H k l z = 0 := by
      rw [Finset.mul_sum, ← h1]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := (mul_eq_zero.mp h2).resolve_left (hw z hz)
    rw [← h3, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have house_zero_2 : ∀ k l, G k l = 0 := by
    intro k l
    let _ := σ.toAlgebra
    have coefficient_linear_map_3 := (coordinate_descent_of_basis i hσ b hc).comp _ finProdFinEquiv.symm.injective
    have := hdisj (d * m) (fun j => i (b (finProdFinEquiv.symm j).1) * c (finProdFinEquiv.symm j).2)
      (fun j => G (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)
      (fun j => H (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1) V hVo h_ne_zero_681 coefficient_linear_map_3
      (fun j => hGH _ _)
      (fun z hz => (finProdFinEquiv.symm.sum_comp
        (fun p => i (b p.1) * c p.2 * H p.2 p.1 z)).trans (hsum z hz))
      (finProdFinEquiv (l, k))
    simpa using this
  have h_mem_816 : ∀ k, ∀ z ∈ V, eval₂ i (fun c => the_102 M Ω z c) (Q k) = 0 := by
    intro k z hz
    rw [eval_weighted_homogeneous_smul_1 (Q k) (hsupp k) z hz, h_mem_1351 k z hz]
    have hH : ∀ l, H k l z = 0 := fun l =>
      AbelianVariety_1.is_coordinate_pullback.integral_frame_root_estimate A ψ (house_zero_2 k l ▸ hGH k l) z hz
    simp [hH]
  obtain ⟨z₀, hz₀⟩ := h_ne_zero_681
  have hQ : ∀ k, Q k ∈ period_relation_ideal L i Ω M := fun k =>
    (mem_theta_ideal_iff _ _ _).2 (local_vanishing_of_theta_relation h_loc_17868 i h_mem_2487 (Q k) hVo hz₀ (h_mem_816 k))
  rw [h_loc_19951]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hQ k))

public theorem intermediate_field_scheme_criterion : period_matrix_condition_of_uniformization := by
  intro h_loc_17868 hhom h_ne_126 log_height_rat_cast_le_1 _ M hM h_loc_9582 K _ A σ Ω U t u N h_mem_2487 hA L _ _ _ j i y hσ hy h_loc_20120
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap, mem_theta_ideal_iff]
    rw [mem_theta_ideal_iff] at hP
    intro z
    simpa [eval₂_map] using hP z
  · intro P hP
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have hcont : Continuous fun z => the_102 M Ω z (standard_derivation_conditions hM) :=
      (ComplexDifferentialRank.differentiable_theta_value h_mem_2487.2 _).continuous
    obtain ⟨z₁, hz₁⟩ := continuous_matrix_spec A.dim M Ω h_mem_2487 (standard_derivation_conditions hM)
    have h_ne_zero_1096 : IsOpen {z | the_102 M Ω z (standard_derivation_conditions hM) ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    obtain ⟨V, h_arg_6409, hVo, h_ne_zero_681, hD⟩ := exists_common_open_refinement
      (fun c V => ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.coordinate_field_of_two_families)
        (h : Fin n → (Fin A.dim → ℂ) → ℂ), (∀ k, A.is_coordinate_pullback (A.matrix_period_point u N M) (f k) (h k) V) ∧
        ∀ z ∈ V, theta_coordinate_of_period_matrix hM Ω c z = ∑ k, i (a k) * h k z)
      (fun c V W hW ⟨n, a, f, h, hf, he⟩ =>
        ⟨n, a, f, h, fun k => (hf k).mono hW, fun z hz => he z (hW hz)⟩)
      (fun c V₀ ho eva_108 => by
        obtain ⟨n, a, f, szp_100⟩ := log_height_rat_cast_le_1 M hM h_loc_9582 K A σ Ω U t u N h_mem_2487 hA L j i y hσ hy h_loc_20120 c
        obtain ⟨h, V, hV, hVo, h_ne_zero_681, hf, he⟩ := szp_100 V₀ ho eva_108
        exact ⟨V, hV, hVo, h_ne_zero_681, n, a, f, h, hf, he⟩)
      h_ne_zero_1096 ⟨z₁, hz₁⟩
    have hr : ∀ c, complex_chart_condition A (A.matrix_period_point u N M) i (Module.finBasis K L) V
        fun z => theta_coordinate_of_period_matrix hM Ω c z := by
      intro c
      obtain ⟨n, a, f, h, hf, he⟩ := hD c
      exact (section_condition_finset_sum Finset.univ fun k _ =>
        coordinate_pullback_const_mul hσ (hf k) (a k)).congr fun z hz => (he z hz).symm
    have hdisj := (h_ne_126 _ A σ U t u N M hM hA.1 hA.2.1).2.2
    have hθ : ∀ z ∈ V, the_102 M Ω z (standard_derivation_conditions hM) ≠ 0 := fun z hz => h_arg_6409 hz
    rcases Nat.eq_zero_or_pos A.dim with hg | hg
    · refine coordinate_pullback_basis_extension hσ hM h_mem_2487 h_loc_17868 hdisj hVo h_ne_zero_681 hr hP (fun _ => 1)
        (fun _ _ => one_ne_zero) fun Q _ z _ => ?_
      simp only [theta_coordinate_of_period_matrix, theta_value_eq_one_1 hg, div_one, one_mul]
    · rw [← sum_homogeneousComponent P]
      refine Ideal.sum_mem _ fun e _ => ?_
      refine coordinate_pullback_basis_extension hσ hM h_mem_2487 h_loc_17868 hdisj hVo h_ne_zero_681 hr
        (hhom A.dim M hg ℂ (RingHom.id ℂ) Ω h_mem_2487 P hP e)
        (fun z => the_102 M Ω z (standard_derivation_conditions hM) ^ e)
        (fun z hz => pow_ne_zero _ (hθ z hz)) fun Q hQ z hz => ?_
      have h_loc_6632 : Q.IsHomogeneous e := fun α hα =>
        homogeneousComponent_isHomogeneous e P (hQ α hα)
      rw [← eval_homogeneous_mul_1 i h_loc_6632]
      congr 1
      funext c
      rw [theta_coordinate_of_period_matrix, mul_div_cancel₀ _ (hθ z hz)]

end w_arith.AbelianHeights_1
