import P.IteratedRatioAnalyticCriterion_M10177
set_option autoImplicit false

namespace ValuedFieldExtensions_3.coordinate_valuation_1
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal
noncomputable section
variable {σ : RationalUltrascale} {ι : Type}

theorem eventually_rep_aeval (g : MvPolynomial ι σ.Q) (p : σ.I → MvPolynomial ι base_field) (S : Finset (ι →₀ ℕ)) (hS : ∀ i, ∀ α ∉ S, (p i).coeff α = 0)
    (h : ∀ α, ∀ᶠ i in σ.U, σ.rep (g.coeff α) i = (p i).coeff α) (z : ι → σ.Q) :
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  obtain ⟨G, hG⟩ := exists_mv_polynomial_of_finite_support (R := σ.I → base_field) S (fun α i => (p i).coeff α) fun α a => funext fun i => hS i α a
  have e1 : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) G = g := MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; exact ((σ.coe_rep _).symm.trans (Germ.coe_eq.2 (h α))).symm
  have e2 : ∀ i, MvPolynomial.map (Pi.evalRingHom (fun _ => base_field) i) G = p i := fun i => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; rfl
  refine (σ.eventually_rep_eq (f := eval (fun j => σ.rep (z j)) G) ?_).mono fun i e => e.trans ?_
  · refine ((map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) _ G).trans ?_).symm
    rw [e1]
    exact congrArg (eval · g) (funext fun j => σ.coe_rep (z j))
  · refine (map_eval (Pi.evalRingHom (fun _ => base_field) i) _ G).trans ?_
    rw [e2]; rfl
theorem eventually_representative_aeval_1 (g : MvPolynomial ι σ.Q) : ∃ p : σ.I → MvPolynomial ι base_field, ∀ z : ι → σ.Q,
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  classical
  choose p hp using fun i => exists_mv_polynomial_of_finite_support g.support (fun α => if α ∈ g.support then σ.rep (g.coeff α) i else 0) fun α a => if_neg a
  refine ⟨p, eventually_rep_aeval g p g.support (fun i α a => (hp i α).trans (if_neg a)) fun α => ?_⟩
  by_cases a : α ∈ g.support
  · exact .of_forall fun i => ((hp i α).trans (if_pos a)).symm
  · rw [notMem_support_iff.1 a]
    exact σ.zero_section_action.mono fun i e => e.trans ((hp i α).trans (if_neg a)).symm
theorem representative_apply_linear (D : FermionicVacuumRelations σ) (z : Fin (D.M + 1) → σ.Q) :
    ∀ᶠ i in σ.U, (fun j => σ.rep (cont_diff_at_complex_linear_apply D.F z j) i) = cont_diff_at_complex_linear_apply (D.f i) fun j => σ.rep (z j) i :=
  (eventually_all.2 fun j => eventually_rep_aeval (D.F j) (D.f · j) (Finsupp.finite_of_degree_le D.δ).toFinset
    (fun i α a => (D.homogeneous_entries i j).coeff_eq_zero fun e => a ((Set.Finite.mem_toFinset _).2 e.le)) (D.lim j) z).mono fun _ => funext
theorem exists_eventually_eq_representatives [Finite ι] (z : σ.I → ι → base_field) : ∃ w : ι → σ.Q, ∀ᶠ i in σ.U, (fun j => σ.rep (w j) i) = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → base_field) : σ.Q), (eventually_all.2 fun j => σ.eventually_rep_mk_eq fun i => z i j).mono fun _ => funext⟩
theorem ultraproduct_zero_locus_iff [Fintype ι] (I : Ideal (MvPolynomial ι σ.Q)) : ∃ V : σ.I → Set (ι → base_field), (∀ i, 0 ∉ V i) ∧
    ∀ z : ι → σ.Q, z ≠ 0 ∧ I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose p hp using fun g : MvPolynomial ι σ.Q => eventually_representative_aeval_1 g
  refine ⟨fun i => {z | z ≠ 0 ∧ ∀ g ∈ s, aeval z (p g i) = 0}, fun i h => h.1 rfl, fun z => ⟨fun h => (σ.eventually_ne_zero_of_meromorphic_germ h.1).and
    ((eventually_all_finset s).2 fun g a => ((hp g z).and (σ.eventually_rep_eq_zero (aeval z g))).mono fun i e =>
      e.1.symm.trans (e.2.2 (h.2 (hs.le (Submodule.subset_span a))))), fun h => ⟨?_, hs.ge.trans (Submodule.span_le.2 fun g a => ?_)⟩⟩⟩
  · rintro rfl
    obtain ⟨i, a, b⟩ := (h.and σ.zero_section_action).exists
    exact a.1 (funext fun _ => b)
  · obtain ⟨i, u, v, w⟩ := (h.and ((hp g z).and (σ.eventually_rep_eq_zero (aeval z g)))).exists
    exact w.1 (v.trans (u.2 g a))
theorem eventually_maps_zero_locus (D : FermionicVacuumRelations σ) : ∃ V : σ.I → Set (Fin (D.M + 1) → base_field), (∀ i, 0 ∉ V i) ∧
    (∀ z, z ≠ 0 ∧ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i) ∧ ∀ᶠ i in σ.U, ∀ z ∈ V i, cont_diff_at_complex_linear_apply (D.f i) z ∈ V i := by
  obtain ⟨V, v0, a⟩ := ultraproduct_zero_locus_iff D.I
  refine ⟨V, v0, a, by_contra fun n => ?_⟩
  obtain ⟨z, hz⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i => not_forall.1).choice
  obtain ⟨w, e⟩ := exists_eventually_eq_representatives z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ (Classical.not_imp.1 q.1).1)
  obtain ⟨i, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := (hz.and (e.and (((a _).1 ⟨mt (D.nd w v.2) v.1, annihilation_of_stable_ideal D.maps v.2⟩).and (representative_apply_linear D w)))).exists
  rw [definable_exists_finite_coefficient_data, definable_formula_exists_arrays] at eva_104
  exact bracket_quadratic_form_le fun _ => eva_104
theorem exists_ultraproduct_solution (D : FermionicVacuumRelations σ) {x} (hx : x ∈ D.P) (h : σ.I → (Fin (D.M + 1) → base_field) → ℝ)
    (hs : ∀ i (c : base_field) z, c ≠ 0 → h i (c • z) = h i z) : ∃ z : Fin (D.M + 1) → σ.Q, z ≠ 0 ∧ D.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q z ∧ ∀ᶠ i in σ.U,
      h i (fun j => σ.rep (x j) i) ≤ h i (fun j => σ.rep (z j) i) ∧
        h i (fun j => σ.rep (cont_diff_at_complex_linear_apply D.F z j) i) ≤ h i (fun j => σ.rep (z j) i) := by
  obtain ⟨V, v0, a, b⟩ := eventually_maps_zero_locus D
  have k : ∀ᶠ i in σ.U, ∃ z, z ∈ V i ∧ h i (fun j => σ.rep (x j) i) ≤ h i z ∧ h i (cont_diff_at_complex_linear_apply (D.f i) z) ≤ h i z := by
    filter_upwards [b, (a x).1 ⟨hx.1, hx.2.1⟩, hx.2.2.2] with i b v ⟨m, n, c, l, e⟩
    have o : ∀ k, (cont_diff_at_complex_linear_apply (D.f i))^[k] (fun j => σ.rep (x j) i) ∈ V i := fun k => Set.MapsTo.iterate b k v
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := (Finset.range n).exists_max_image (fun k => h i ((cont_diff_at_complex_linear_apply (D.f i))^[k] fun j => σ.rep (x j) i))
      ⟨m, Finset.mem_range.2 l⟩
    refine ⟨_, o k, mul_106 0 (Finset.mem_range.2 (Nat.zero_lt_of_lt l)), ?_⟩
    rw [← Function.iterate_succ_apply' (cont_diff_at_complex_linear_apply (D.f i))]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 shifted_commutator_sandwich_eq_zero)).eq_or_lt with r | r
    · rw [r, e, hs _ _ _ fun c0 => v0 i (by simpa only [e, c0, zero_smul] using o n)]
      exact mul_106 m (Finset.mem_range.2 l)
    · exact mul_106 _ (Finset.mem_range.2 r)
  obtain ⟨z, hz⟩ := k.choice
  obtain ⟨w, e⟩ := exists_eventually_eq_representatives z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ q.1.1)
  refine ⟨w, v.1, v.2, ?_⟩
  filter_upwards [hz, e, representative_apply_linear D w] with i bracket_quadratic_form_le definable_formula_exists_arrays eva_104
  rw [eva_104, definable_formula_exists_arrays]
  exact bracket_quadratic_form_le.2

end
end ValuedFieldExtensions_3.coordinate_valuation_1
