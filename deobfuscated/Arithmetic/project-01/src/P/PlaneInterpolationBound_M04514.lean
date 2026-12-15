module
public import P.MatrixPeriodPoint_M13652
public import P.DifferentiableThetaValue_M59562

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

theorem differentiable_polynomial_eval_1 {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → E → ℂ) (hf : ∀ c, Differentiable ℂ (f c)) (P : MvPolynomial ι ℂ) :
    Differentiable ℂ fun t => eval (fun c => f c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using differentiable_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p c hp => simp only [map_mul, eval_X]; exact hp.mul (hf c)

theorem theta_polynomial_vanishes_of_open (h_loc_17868 : dedekind_extension_condition_8)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (P : MvPolynomial (Der_100 g M) ℂ)
    {V : Set (Fin g → ℂ)} (hV : IsOpen V) (eva_108 : V.Nonempty)
    (h0 : ∀ z ∈ V, eval (fun c => the_102 M τ z c) P = 0) (z : Fin g → ℂ) :
    eval (fun c => the_102 M τ z c) P = 0 := by
  obtain ⟨z₀, hz₀⟩ := eva_108
  set φ : ℂ → ℂ := fun t => eval (fun c => the_102 M τ (z₀ + t • (z - z₀)) c) P with hφ
  have hd : Differentiable ℂ φ :=
    differentiable_polynomial_eval_1 (fun c t => the_102 M τ (z₀ + t • (z - z₀)) c)
      (fun c => h_loc_17868 g M τ hτ c z₀ (z - z₀)) P
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have exi_115 : φ =ᶠ[nhds 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ nhds (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) exi_115 (Set.mem_univ 1)
  simpa [hφ] using this

theorem eval_hom_theta_apply {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => the_102 M τ z c) P z =
      eval (fun c => the_102 M τ z c) (map i P) := by
  rw [eval_map]
  change Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z (eval₂Hom _ _ P) = _
  rw [MvPolynomial.map_eval₂Hom]
  rfl

theorem mem_theta_ideal_iff {L : Type} [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (Der_100 g M) L) :
    P ∈ period_relation_ideal L i τ M ↔ ∀ z, eval (fun c => the_102 M τ z c) (map i P) = 0 := by
  rw [period_relation_ideal, RingHom.mem_ker, funext_iff]
  simp only [eval_hom_theta_apply, Pi.zero_apply]

theorem theta_relation_of_open_vanishing_1 (h_loc_17868 : dedekind_extension_condition_8) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ)
    (P : MvPolynomial (Der_100 g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V)
    (eva_108 : V.Nonempty) (h0 : ∀ z ∈ V, eval (fun c => the_102 M τ z c) (map i P) = 0) :
    P ∈ period_relation_ideal L i τ M :=
  (mem_theta_ideal_iff i τ P).2 (theta_polynomial_vanishes_of_open h_loc_17868 hτ _ hV eva_108 h0)

section Cone

variable (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M)

abbrev period_quotient [(period_relation_ideal L i τ M).IsPrime] : Type :=
  FractionRing (MvPolynomial (Der_100 g M) L ⧸ period_relation_ideal L i τ M)

def prime_coordinate_map [(period_relation_ideal L i τ M).IsPrime] :
    MvPolynomial (Der_100 g M) L →ₐ[L] period_quotient M L i τ :=
  (IsScalarTower.toAlgHom L (MvPolynomial (Der_100 g M) L ⧸ period_relation_ideal L i τ M)
    (period_quotient M L i τ)).comp (Ideal.Quotient.mkₐ L (period_relation_ideal L i τ M))

theorem prime_period_evaluation_compatible [(period_relation_ideal L i τ M).IsPrime] :
    period_evaluation_compatible L i τ M (period_quotient M L i τ) (prime_coordinate_map M L i τ) := by
  ext P
  simp only [RingHom.mem_ker, prime_coordinate_map, AlgHom.coe_comp, Function.comp_apply,
    IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem theta_relation_of_open_vanishing [(period_relation_ideal L i τ M).IsPrime] (h_loc_17868 : dedekind_extension_condition_8)
    (hτ : Siegel_1 τ) (P Q : MvPolynomial (Der_100 g M) L) {V : Set (Fin g → ℂ)}
    (hV : IsOpen V) (eva_108 : V.Nonempty)
    (h : ∀ z ∈ V, eval (fun c => the_102 M τ z c) (map i P) =
      eval (fun c => the_102 M τ z c) (map i Q)) :
    prime_coordinate_map M L i τ P = prime_coordinate_map M L i τ Q := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker]
  change P - Q ∈ RingHom.ker (prime_coordinate_map M L i τ).toRingHom
  rw [show RingHom.ker (prime_coordinate_map M L i τ).toRingHom = period_relation_ideal L i τ M from
    prime_period_evaluation_compatible M L i τ]
  exact theta_relation_of_open_vanishing_1 h_loc_17868 i hτ _ hV eva_108 fun z hz => by simp [h z hz]

end Cone


open CategoryTheory AlgebraicGeometry

namespace AbelianVariety_1

private lemma section_value_restrict_1 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    sectionValue_1 P U' (Y.presheaf.map (homOfLE hle).op s) = sectionValue_1 P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  rw [sectionValue_1, sectionValue_1, dif_pos h, dif_pos h']
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma section_value_add_1 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    sectionValue_1 P U (s + s') = sectionValue_1 P U s + sectionValue_1 P U s' := by
  simp only [sectionValue_1, dif_pos h, map_add]

private lemma section_value_mul {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s s' : Γ(Y, U)) :
    sectionValue_1 P U (s * s') = sectionValue_1 P U s * sectionValue_1 P U s' := by
  simp only [sectionValue_1, dif_pos h, map_mul]

variable {F : Type} [Field F] (A : AbelianVariety_1 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.poi_100 σ)

private lemma nonempty_inf_opens {U U' : A.toOver.left.Opens} (hU : Nonempty (U : Set A.toOver.left))
    (hU' : Nonempty (U' : Set A.toOver.left)) :
    Nonempty ((U ⊓ U' : A.toOver.left.Opens) : Set A.toOver.left) := by
  obtain ⟨⟨x, hx⟩⟩ := hU
  obtain ⟨⟨x', hx'⟩⟩ := hU'
  obtain ⟨y, hy, hy'⟩ := nonempty_preirreducible_inter U.isOpen U'.isOpen ⟨x, hx⟩ ⟨x', hx'⟩
  exact ⟨⟨y, hy, hy'⟩⟩

theorem is_coordinate_pullback.mono {f : A.coordinate_field_of_two_families} {h : (Fin n → ℂ) → ℂ} {V V' : Set (Fin n → ℂ)}
    (hf : A.is_coordinate_pullback ψ f h V) (hV : V' ⊆ V) : A.is_coordinate_pullback ψ f h V' := by
  obtain ⟨U, hU, s, hs, wed_100⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => wed_100 z (hV hz)⟩

private lemma is_coordinate_pullback.coordinate_representation_binop {f f' : A.coordinate_field_of_two_families} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.is_coordinate_pullback ψ f h V) (hf' : A.is_coordinate_pullback ψ f' h' V)
    (op : ∀ W : A.toOver.left.Opens, Γ(A.toOver.left, W) → Γ(A.toOver.left, W) →
      Γ(A.toOver.left, W))
    (submodule_family_closed : ℂ → ℂ → ℂ) (opf : A.coordinate_field_of_two_families → A.coordinate_field_of_two_families → A.coordinate_field_of_two_families)
    (h_loc_18476 : ∀ (W : A.toOver.left.Opens) [Nonempty W] (s s' : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom (op W s s') =
        opf ((A.toOver.left.germToFunctionField W).hom s)
          ((A.toOver.left.germToFunctionField W).hom s'))
    (com_102 : ∀ (W : A.toOver.left.Opens) (P : Spec (.of ℂ) ⟶ A.toOver.left), ⊤ ≤ P ⁻¹ᵁ W →
      ∀ s s' : Γ(A.toOver.left, W),
        sectionValue_1 P W (op W s s') = submodule_family_closed (sectionValue_1 P W s) (sectionValue_1 P W s')) :
    A.is_coordinate_pullback ψ (opf f f') (fun z => submodule_family_closed (h z) (h' z)) V := by
  obtain ⟨U, hU, s, hs, wed_100⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  obtain ⟨x⟩ := A.nonempty_inf_opens hU hU'
  refine ⟨U ⊓ U', ⟨⟨x.1, x.2⟩⟩, op _ (A.toOver.left.presheaf.map (homOfLE inf_le_left).op s)
    (A.toOver.left.presheaf.map (homOfLE inf_le_right).op s'), ?_, fun z hz => ?_⟩
  · rw [h_loc_18476, ← hs, ← hs']
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
  · have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(wed_100 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨h3, ?_⟩
    show submodule_family_closed (h z) (h' z) = _
    rw [com_102 _ _ h3, section_value_restrict_1 _ _ _ h3, section_value_restrict_1 _ _ _ h3, (wed_100 z hz).2,
      (hv' z hz).2]

theorem is_coordinate_pullback.add {f f' : A.coordinate_field_of_two_families} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.is_coordinate_pullback ψ f h V) (hf' : A.is_coordinate_pullback ψ f' h' V) :
    A.is_coordinate_pullback ψ (f + f') (h + h') V :=
  hf.coordinate_representation_binop A ψ hf' (fun _ => (· + ·)) (· + ·) (· + ·) (fun _ _ _ _ => map_add _ _ _)
    fun _ P hP s s' => section_value_add_1 P hP s s'

theorem is_coordinate_pullback.mul {f f' : A.coordinate_field_of_two_families} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.is_coordinate_pullback ψ f h V) (hf' : A.is_coordinate_pullback ψ f' h' V) :
    A.is_coordinate_pullback ψ (f * f') (h * h') V :=
  hf.coordinate_representation_binop A ψ hf' (fun _ => (· * ·)) (· * ·) (· * ·) (fun _ _ _ _ => map_mul _ _ _)
    fun _ P hP s s' => section_value_mul P hP s s'

theorem coordinate_pullback_of_constant_embedding (k : F) (V : Set (Fin n → ℂ)) :
    A.is_coordinate_pullback ψ (algebraMap F A.coordinate_field_of_two_families k) (fun _ => σ k) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv k), rfl,
    fun z _ => ⟨fun _ _ => trivial, ?_⟩⟩
  have hw : (Additive.toMul (ψ z)).left ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ) :=
    Over.w (Additive.toMul (ψ z))
  have htop : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [sectionValue_1, dif_pos htop]
  have key : ∀ (Q : Spec (.of ℂ) ⟶ Spec (.of F)) (e : ⊤ ≤ Q ⁻¹ᵁ ⊤),
      Q = Spec.map (CommRingCat.ofHom σ) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (Q.appLE ⊤ ⊤ e ((Scheme.ΓSpecIso (.of F)).inv k)) = σ k := by
    rintro Q e rfl
    rw [show (Spec.map (CommRingCat.ofHom σ)).appLE ⊤ ⊤ e =
      (Spec.map (CommRingCat.ofHom σ)).appTop from Scheme.Hom.appLE_eq_app _]
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp
  show σ k = _
  rw [← key _ (fun _ _ => trivial) hw]
  congr 1

theorem is_coordinate_pullback.plane_interpolation_bound {f : A.coordinate_field_of_two_families} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.is_coordinate_pullback ψ f h V) (hf' : A.is_coordinate_pullback ψ f h' V) : ∀ z ∈ V, h z = h' z := by
  obtain ⟨U, hU, s, hs, wed_100⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  intro z hz
  obtain ⟨x⟩ := A.nonempty_inf_opens hU hU'
  have inj := @Scheme.germToFunctionField_injective _ _ (U ⊓ U') ⟨⟨x.1, x.2⟩⟩
  have h3 : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
    fun y hy => ⟨(wed_100 z hz).1 hy, (hv' z hz).1 hy⟩
  have hres : A.toOver.left.presheaf.map (homOfLE (inf_le_left : U ⊓ U' ≤ U)).op s =
      A.toOver.left.presheaf.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op s' := by
    apply inj
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
    exact hs.trans hs'.symm
  rw [(wed_100 z hz).2, (hv' z hz).2, ← section_value_restrict_1 _ inf_le_left s h3,
    ← section_value_restrict_1 _ inf_le_right s' h3, hres]

theorem is_coordinate_pullback.congr {f : A.coordinate_field_of_two_families} {h h' : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.is_coordinate_pullback ψ f h V) (hh : ∀ z ∈ V, h z = h' z) : A.is_coordinate_pullback ψ f h' V := by
  obtain ⟨U, hU, s, hs, wed_100⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => ⟨(wed_100 z hz).1, (hh z hz).symm.trans (wed_100 z hz).2⟩⟩

theorem coordinate_pullback_sum {m : ℕ} (c : Fin m → F) (f : Fin m → A.coordinate_field_of_two_families)
    (h : Fin m → (Fin n → ℂ) → ℂ) {V : Set (Fin n → ℂ)}
    (hf : ∀ k, A.is_coordinate_pullback ψ (f k) (h k) V) :
    A.is_coordinate_pullback ψ (∑ k, algebraMap F A.coordinate_field_of_two_families (c k) * f k)
      (fun z => ∑ k, σ (c k) * h k z) V := by
  suffices ∀ s : Finset (Fin m), A.is_coordinate_pullback ψ (∑ k ∈ s, algebraMap F A.coordinate_field_of_two_families (c k) * f k)
      (fun z => ∑ k ∈ s, σ (c k) * h k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using A.coordinate_pullback_of_constant_embedding ψ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((A.coordinate_pullback_of_constant_embedding ψ (c k) V).mul A ψ (hf k)).add A ψ ih).congr A ψ ?_
    intro z _
    simp [Finset.sum_insert hk]

end AbelianVariety_1

section h_arg_11955

variable {L : Type} [Field L]

def eval_theta_polynomial (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) : ℂ :=
  eval (fun c => the_102 M τ z c) (map i P)

variable {i : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

@[simp] theorem eval_theta_polynomial_mul (P Q : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    eval_theta_polynomial i τ M (P * Q) z = eval_theta_polynomial i τ M P z * eval_theta_polynomial i τ M Q z := by
  simp [eval_theta_polynomial]

@[simp] theorem eval_theta_polynomial_add (P Q : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    eval_theta_polynomial i τ M (P + Q) z = eval_theta_polynomial i τ M P z + eval_theta_polynomial i τ M Q z := by
  simp [eval_theta_polynomial]

@[simp] theorem eval_theta_polynomial_const (a : L) (z : Fin g → ℂ) :
    eval_theta_polynomial i τ M (C a : MvPolynomial (Der_100 g M) L) z = i a := by
  simp [eval_theta_polynomial]

@[simp] theorem eval_theta_polynomial_one (z : Fin g → ℂ) :
    eval_theta_polynomial i τ M (1 : MvPolynomial (Der_100 g M) L) z = 1 := by
  simp [eval_theta_polynomial]

@[simp] theorem eval_theta_polynomial_var (c : Der_100 g M) (z : Fin g → ℂ) :
    eval_theta_polynomial i τ M (X c : MvPolynomial (Der_100 g M) L) z = the_102 M τ z c := by
  simp [eval_theta_polynomial]

variable [(period_relation_ideal L i τ M).IsPrime]

theorem ker_prime_coordinate_map :
    RingHom.ker (prime_coordinate_map M L i τ) = period_relation_ideal L i τ M :=
  prime_period_evaluation_compatible M L i τ

theorem coordinate_ne_zero_of_theta_eval {Q : MvPolynomial (Der_100 g M) L} {z : Fin g → ℂ}
    (hz : eval_theta_polynomial i τ M Q z ≠ 0) : prime_coordinate_map M L i τ Q ≠ 0 := by
  intro h0
  have hmem : Q ∈ period_relation_ideal L i τ M := by
    rw [← ker_prime_coordinate_map]
    exact RingHom.mem_ker.2 h0
  exact hz ((mem_theta_ideal_iff i τ Q).1 hmem z)

private lemma eval_theta_eq_of_coordinate_map_eq {P Q : MvPolynomial (Der_100 g M) L}
    (h : prime_coordinate_map M L i τ P = prime_coordinate_map M L i τ Q) (z : Fin g → ℂ) :
    eval_theta_polynomial i τ M P z = eval_theta_polynomial i τ M Q z := by
  have hmem : P - Q ∈ period_relation_ideal L i τ M := by
    rw [← ker_prime_coordinate_map, RingHom.mem_ker, map_sub, h, sub_self]
  have := (mem_theta_ideal_iff i τ _).1 hmem z
  rw [map_sub, eval_sub, sub_eq_zero] at this
  exact this

variable (i τ M) in
def represents_on_set (x : period_quotient M L i τ) (w : (Fin g → ℂ) → ℂ) (V : Set (Fin g → ℂ)) :
    Prop :=
  ∃ P Q : MvPolynomial (Der_100 g M) L,
    x = prime_coordinate_map M L i τ P / prime_coordinate_map M L i τ Q ∧
      ∀ z ∈ V, eval_theta_polynomial i τ M Q z ≠ 0 ∧ w z = eval_theta_polynomial i τ M P z / eval_theta_polynomial i τ M Q z

variable {x x' : period_quotient M L i τ} {w w' : (Fin g → ℂ) → ℂ} {V V' : Set (Fin g → ℂ)}

theorem represents_on_set.mono (hx : represents_on_set M i τ x w V) (h : V' ⊆ V) :
    represents_on_set M i τ x w V' := by
  obtain ⟨P, Q, hx, wed_100⟩ := hx
  exact ⟨P, Q, hx, fun z hz => wed_100 z (h hz)⟩

theorem represents_on_set.congr (hx : represents_on_set M i τ x w V) (h : ∀ z ∈ V, w z = w' z) :
    represents_on_set M i τ x w' V := by
  obtain ⟨P, Q, hx, wed_100⟩ := hx
  exact ⟨P, Q, hx, fun z hz => ⟨(wed_100 z hz).1, (h z hz).symm.trans (wed_100 z hz).2⟩⟩

theorem represents_on_set.eq (h_loc_17868 : dedekind_extension_condition_8) (hτ : Siegel_1 τ) (hV : IsOpen V)
    (eva_108 : V.Nonempty) (hx : represents_on_set M i τ x w V) (hx' : represents_on_set M i τ x' w V) :
    x = x' := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := eva_108
  have hQ := coordinate_ne_zero_of_theta_eval (hPQ z₀ hz₀).1
  have hQ' := coordinate_ne_zero_of_theta_eval (hPQ' z₀ hz₀).1
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul]
  refine theta_relation_of_open_vanishing M L i τ h_loc_17868 hτ _ _ hV ⟨z₀, hz₀⟩ fun z hz => ?_
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_loc_21736, h2'⟩ := hPQ' z hz
  have := h2.symm.trans h2'
  rw [div_eq_div_iff h1 h_loc_21736] at this
  simpa [eval_theta_polynomial] using this

theorem represents_on_set.coordinate_binop_cons (hx : represents_on_set M i τ x w V)
    (hx' : represents_on_set M i τ x w' V) : ∀ z ∈ V, w z = w' z := by
  obtain ⟨P, Q, hx, hPQ⟩ := hx
  obtain ⟨P', Q', hx', hPQ'⟩ := hx'
  intro z hz
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_loc_21736, h2'⟩ := hPQ' z hz
  have hQ := coordinate_ne_zero_of_theta_eval h1
  have hQ' := coordinate_ne_zero_of_theta_eval h_loc_21736
  have heq : prime_coordinate_map M L i τ (P * Q') = prime_coordinate_map M L i τ (P' * Q) := by
    rw [map_mul, map_mul, ← div_eq_div_iff hQ hQ', ← hx, ← hx']
  have := eval_theta_eq_of_coordinate_map_eq heq z
  rw [eval_theta_polynomial_mul, eval_theta_polynomial_mul] at this
  rw [h2, h2', div_eq_div_iff h1 h_loc_21736, this]

variable (i τ M) in
theorem represents_algebra_map (a : L) (V : Set (Fin g → ℂ)) :
    represents_on_set M i τ (algebraMap L _ a) (fun _ => i a) V :=
  ⟨C a, 1, by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes],
    fun z _ => by simp⟩

theorem represents_on_set.add (eva_108 : V.Nonempty) (hx : represents_on_set M i τ x w V)
    (hx' : represents_on_set M i τ x' w' V) : represents_on_set M i τ (x + x') (w + w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  obtain ⟨z₀, hz₀⟩ := eva_108
  have hQ := coordinate_ne_zero_of_theta_eval (hPQ z₀ hz₀).1
  have hQ' := coordinate_ne_zero_of_theta_eval (hPQ' z₀ hz₀).1
  refine ⟨P * Q' + Q * P', Q * Q', by rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul],
    fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_loc_21736, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h_loc_21736], ?_⟩
  rw [Pi.add_apply, h2, h2', div_add_div _ _ h1 h_loc_21736]
  simp

theorem represents_on_set.mul (hx : represents_on_set M i τ x w V)
    (hx' : represents_on_set M i τ x' w' V) : represents_on_set M i τ (x * x') (w * w') V := by
  obtain ⟨P, Q, rfl, hPQ⟩ := hx
  obtain ⟨P', Q', rfl, hPQ'⟩ := hx'
  refine ⟨P * P', Q * Q', by rw [div_mul_div_comm, map_mul, map_mul], fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hPQ z hz
  obtain ⟨h_loc_21736, h2'⟩ := hPQ' z hz
  refine ⟨by simp [h1, h_loc_21736], ?_⟩
  rw [Pi.mul_apply, h2, h2', div_mul_div_comm]
  simp

theorem represents_on_set_linear_combination (eva_108 : V.Nonempty) {m : ℕ} (a : Fin m → L)
    (x : Fin m → period_quotient M L i τ) (w : Fin m → (Fin g → ℂ) → ℂ)
    (hx : ∀ k, represents_on_set M i τ (x k) (w k) V) :
    represents_on_set M i τ (∑ k, algebraMap L _ (a k) * x k) (fun z => ∑ k, i (a k) * w k z) V := by
  suffices ∀ s : Finset (Fin m), represents_on_set M i τ (∑ k ∈ s, algebraMap L _ (a k) * x k)
      (fun z => ∑ k ∈ s, i (a k) * w k z) V from this Finset.univ
  intro s
  refine Finset.induction_on s ?_ ?_
  · simpa using represents_algebra_map M i τ 0 V
  · intro k s hk ih
    rw [Finset.sum_insert hk]
    refine (((represents_algebra_map M i τ (a k) V).mul (hx k)).add eva_108 ih).congr ?_
    intro z _
    simp [Finset.sum_insert hk]

end h_arg_11955

end w_arith.AbelianHeights_1
