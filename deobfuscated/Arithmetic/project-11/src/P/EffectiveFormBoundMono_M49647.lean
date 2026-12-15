import P.PresentationMatrixData_M52375
import P.EffectiveFormBoundMono_M16453

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Fintype (card)

namespace polynomial_coefficient_bound

private theorem effective_form_bound_mono (hB : bombieri_lang_height_conjecture_1) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem degree_coeff_bound_variable (hB : bombieri_lang_height_conjecture_1) {τ : Type} (i : τ) :
    Bounded_1 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem bounded_of_variable_or_constant (hB : bombieri_lang_height_conjecture_1) {τ : Type} (g : ℕ) :
    Bounded_1 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem bounded_zero_1 (hB : bombieri_lang_height_conjecture_1) {τ : Type} (g : ℕ) :
    Bounded_1 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem slice_bound_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : IndexedCoordinateData ι s s' r' S)
    (k : polynomial_family_space ι s s' r') : slice_intersection_dimension_bound (z.map f) k = f (slice_intersection_dimension_bound z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem universal_coordinate_data_map_eval {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : IndexedCoordinateData ι s s' r' S) :
    (universal_coordinate_data ι s s' r').map (aeval (R := ℤ) (slice_intersection_dimension_bound z)).toRingHom = z := by
  cases z
  simp [IndexedCoordinateData.map, universal_coordinate_data, slice_intersection_dimension_bound]

private theorem subset_coordinate_evaluation (hN : coordinate_data_map_compatibility) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : AnalyticLocalSection σ s s' r) {R : Type} [CommRing R] (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.subset_coordinate_polynomial z i = aeval (slice_intersection_dimension_bound z) (κ.subset_coordinate_polynomial (universal_coordinate_data (σ ⊕ Fin r) s s' r') i)) ∧
      κ.exists_valuation_adapted_coordinates z = aeval (slice_intersection_dimension_bound z) (κ.exists_valuation_adapted_coordinates (universal_coordinate_data (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.eval2_pderiv_sum_smul_map z i = Prod.map (aeval (slice_intersection_dimension_bound z)) (Prod.map (aeval (slice_intersection_dimension_bound z)) id)
        (κ.eval2_pderiv_sum_smul_map (universal_coordinate_data (σ ⊕ Fin r) s s' r') i)) ∧
      κ.local_exponent_sum_sub_correction z D W l' = Prod.map (aeval (slice_intersection_dimension_bound z)) (Prod.map (aeval (slice_intersection_dimension_bound z)) id)
        (κ.local_exponent_sum_sub_correction (universal_coordinate_data (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (slice_intersection_dimension_bound z)).toRingHom
      (universal_coordinate_data (σ ⊕ Fin r) s s' r')
  rw [universal_coordinate_data_map_eval] at h
  exact h

open scoped Classical in
def rename_polynomial_family {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : IndexedCoordinateData ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : polynomial_family_space ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, slice_intersection_dimension_bound name k = some (nm p) then X (.inr h.choose) else 0

private theorem coordinate_polynomial_bounded_one (hB : bombieri_lang_height_conjecture_1) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : IndexedCoordinateData ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : polynomial_family_space ι s s' r') :
    Bounded_1 1 (rename_polynomial_family (γ := γ) name nm k) := by
  unfold rename_polynomial_family
  split_ifs
  exacts [degree_coeff_bound_variable hB _, bounded_zero_1 hB 1]

private theorem indexed_coordinate_evaluation {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : IndexedCoordinateData ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (h_arg_11621 : ∀ k φ, slice_intersection_dimension_bound name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : polynomial_family_space ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (rename_polynomial_family name nm k) = slice_intersection_dimension_bound (name.map fun o => o.elim 0 u) k := by
  rw [slice_bound_map]
  unfold rename_polynomial_family
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : slice_intersection_dimension_bound name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := h_arg_11621 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {EvenHeightInequalities γ Ξ S : Type} [CommRing S]

private theorem aeval_substitution {R : Type} [CommRing R] (θ : EvenHeightInequalities → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : EvenHeightInequalities → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial EvenHeightInequalities ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : bombieri_lang_height_conjecture_1) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : EvenHeightInequalities → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded_1 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S} (h_arg_8866 : bounded_relation_transfer G y w)
    {specialize_coefficients : EvenHeightInequalities → ℚ}
    {weighted_idempotent_presentation : EvenHeightInequalities → S} (hy : ∀ k, aeval y (θ k) = specialize_coefficients k) (hw : ∀ k, aeval w (θ k) = weighted_idempotent_presentation k)
    {P Q : MvPolynomial EvenHeightInequalities ℤ}
    (hP : Bounded_1 b P) (hQ : Bounded_1 b Q) (o : Option Ξ)
    (h : aeval specialize_coefficients Q * o.elim 1 (y ∘ .inr) = aeval specialize_coefficients P) :
    aeval weighted_idempotent_presentation Q * o.elim 1 (w ∘ .inr) = aeval weighted_idempotent_presentation P := by
  have hP' := (hB EvenHeightInequalities (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB EvenHeightInequalities (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded_1 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [bounded_of_variable_or_constant hB 1, degree_coeff_bound_variable hB _]
  have hE : Bounded_1 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (effective_form_bound_mono hB (Nat.le_succ _) hn)
    exact effective_form_bound_mono hB (by omega) hs
  have exi_115 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : EvenHeightInequalities → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aeval_substitution θ u e he, aeval_substitution θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := h_arg_8866 _ hE (by rw [exi_115 y specialize_coefficients hy, h, sub_self])
  rwa [exi_115 w weighted_idempotent_presentation hw, sub_eq_zero] at h0

private theorem bombieri_lang_height_bound_of_relation_transfer (hB : bombieri_lang_height_conjecture_1) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : EvenHeightInequalities → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded_1 1 (θ k)) {y : γ ⊕ Ξ → ℚ} {w : γ ⊕ Ξ → S}
    (h_arg_8866 : bounded_relation_transfer G y w) {specialize_coefficients : EvenHeightInequalities → ℚ} {weighted_idempotent_presentation : EvenHeightInequalities → S} (hy : ∀ k, aeval y (θ k) = specialize_coefficients k)
    (hw : ∀ k, aeval w (θ k) = weighted_idempotent_presentation k) {Φ : Type} {q : Φ → ℚ} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (wed_100 : ∀ p, w (.inr p) = v (nm p)) (chart_coordinate_criterion : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial EvenHeightInequalities ℤ × MvPolynomial EvenHeightInequalities ℤ × ℤ × ℤ) (h₁ : Bounded_1 b Y.1) (h₂ : Bounded_1 b Y.2.1)
    (h : is_etale_polynomial_presentation q chart_coordinate_criterion μ (Prod.map (aeval specialize_coefficients) (Prod.map (aeval specialize_coefficients) id) Y)) :
    is_etale_polynomial_presentation v chart_coordinate_criterion μ (Prod.map (aeval weighted_idempotent_presentation) (Prod.map (aeval weighted_idempotent_presentation) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval specialize_coefficients Y.1 = 0 := h
    have := transfer hB hG hθ h_arg_8866 hy hw h₁ (bounded_zero_1 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval weighted_idempotent_presentation Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ h_arg_8866 hy hw h₁ h₂ (some p)
      (by show aeval specialize_coefficients Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval weighted_idempotent_presentation Y.2.1 * w (.inr p) = aeval weighted_idempotent_presentation Y.1 at this
    rwa [wed_100, hp] at this

end polynomial_coefficient_bound

open polynomial_coefficient_bound in
theorem polynomial_coefficient_bound_holds_1 : polynomial_coefficient_bound := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h_loc_15316 h_arg_8866 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := h_loc_15316.index_property f
  obtain ⟨h_loc_19121, hbase, h_loc_576, h_loc_4271⟩ := polynomial_elimination_of_large_degree_bounds hB σ s 𝓛.s r r' D W l' (𝒩.exists_chart_for_parameter_fiber f) hs hl
  have hG : 2 * local_reconstruction_weight (card σ + r) W D l' + 2 ≤ reconstruction_degree_sum_bound (card σ + r) g W D l' := by
    unfold reconstruction_degree_sum_bound
    omega
  have hθ := coordinate_polynomial_bounded_one (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := indexed_coordinate_evaluation 𝒩.name nm h_loc_15316.named 𝓛.c q
  rw [h_loc_15316.names] at hy
  have hw := indexed_coordinate_evaluation 𝒩.name nm h_loc_15316.named c v
  obtain ⟨h_arg_9411, h_arg_14435, h_arg_14292, h_arg_8349⟩ := subset_coordinate_evaluation hN (𝒩.exists_chart_for_parameter_fiber f) (indexed_data_of_matrices 𝒩.ε x V A ν) D W l'
  obtain ⟨h_arg_754, h_arg_13748, h_arg_9180, h_arg_5055⟩ := subset_coordinate_evaluation hN (𝒩.exists_chart_for_parameter_fiber f) z D W l'
  have unit : ∀ P, Bounded_1 (local_reconstruction_weight (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (slice_intersection_dimension_bound (indexed_data_of_matrices 𝒩.ε x V A ν)) P → IsUnit (aeval (slice_intersection_dimension_bound z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ h_arg_8866 hy hw hP (bounded_of_variable_or_constant hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (h_loc_15316.factorial_smul_alternating_expansion f).1
    rw [h_arg_13748]
    exact unit _ hbase p (hp.trans h_arg_14435)
  · obtain ⟨p, hp⟩ := (h_loc_15316.factorial_smul_alternating_expansion f).2 i
    rw [h_arg_754]
    exact unit _ (h_loc_19121 i) p (hp.trans (h_arg_9411 i))
  · have h := (h_loc_15316.torsion_subgroup_reduction f).1
    rw [h_arg_8349] at h
    rw [h_arg_5055]
    exact bombieri_lang_height_bound_of_relation_transfer hB hG hθ h_arg_8866 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (h_loc_15316.classes f).1) _ h_loc_4271.1 h_loc_4271.2 h
  · have h := (h_loc_15316.torsion_subgroup_reduction f).2 i
    rw [h_arg_14292] at h
    rw [h_arg_9180]
    exact bombieri_lang_height_bound_of_relation_transfer hB hG hθ h_arg_8866 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((h_loc_15316.classes f).2 i) _ (h_loc_576 i).1 (h_loc_576 i).2 h

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
