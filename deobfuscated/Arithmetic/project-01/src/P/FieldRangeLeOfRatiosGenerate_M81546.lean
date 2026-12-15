import P.HomogeneousEliminationData_M21129
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces_1
open Matrix hiding vec
namespace ProjectiveVarieties_1.centralizes_rational_vector.ContinuousEvaluation
variable {n N N' k r : ℕ} {J : Type}

theorem field_range_le_of_ratios_generate {G : E k → J → GeneratedDegreeBound N'} {O : Set (E k)} {Z : E k → CompactChartedSpace n} {ε : ∀ t, (Z t).M → transform_compatible N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {A c₀ c φ Q} (m : LocalFamilyTrivialization G O Z ε s Φ A c₀ c φ Q) (t : O) {x : (Z s).M}
    (hx : x ∈ c₀.source) (h : (c₀ x, t.1) ∈ A) :
    Q (φ (c₀ x, t), t) ∈ con_100 (G t) ∧ ε t (Φ t x) = proj_comp_smul_add (Q (φ (c₀ x, t), t)) := by
  obtain ⟨e, p, -⟩ := m.eq t _ h
  rw [c₀.left_inv hx] at e p
  obtain ⟨-, a, b, -⟩ := p.2.self_of_nhds
  rw [(c t).left_inv p.1, e] at b
  rw [e] at a
  exact ⟨a, b.symm⟩

theorem addition_formula_derivatives {G : E k → J → GeneratedDegreeBound N'} {O : Set (E k)} {Z : E k → CompactChartedSpace n} {ε : ∀ t, (Z t).M → transform_compatible N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} (hs : s ∈ O) (hΦ : Φ ⟨s, hs⟩ = Homeomorph.refl _)
    (mv : ∀ x, ∃ A c₀ c φ Q, LocalFamilyTrivialization G O Z ε s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ A)
    (e : ∀ t, Fin r → (Z t).M → transform_compatible N) (tr : ∀ a b : E N, matrix_family_bilinear_form a b ≠ 0 → trace (proj_comp_smul_add a * proj_comp_smul_add b) ≠ 0)
    (H : ∀ x ∈ con_100 (G s), ∃ T : Fin r → E N' × E k → E N,
      (∀ i, ContinuousAt (T i) (x, s) ∧ matrix_family_bilinear_form (T i (x, s)) (T i (x, s)) ≠ 0) ∧ ∀ᶠ q in 𝓝 (x, s), q.2 ∈ O →
        q.1 ∈ con_100 (G q.2) → ∀ z i, ε q.2 z = proj_comp_smul_add q.1 → e q.2 i z = proj_comp_smul_add (T i q)) :
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0 := by
  refine ((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => ∀ (ht : t ∈ O) i, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0) fun x _ => ?_).mono
      fun t h ht i x => h x trivial ht i
  obtain ⟨A, c₀, c, φ, Q, m, hx, hA⟩ := mv x
  obtain ⟨T, hT, ev⟩ := H _ (field_range_le_of_ratios_generate m ⟨s, hs⟩ hx hA).1
  have period_growth_bounds : ContinuousAt φ (c₀ x, s) := m.smooth.continuousOn.continuousAt (m.isOpen.mem_nhds hA)
  have differential_coefficient_eval : ContinuousAt Q (φ (c₀ x, s), s) := (m.eq ⟨s, hs⟩ _ hA).2.2.2.1.continuousAt
  have nat_matrix_to_real : Tendsto (fun q : E n × E k => (Q (φ q, q.2), q.2)) (𝓝 (c₀ x, s)) (𝓝 (Q (φ (c₀ x, s), s), s)) :=
    (differential_coefficient_eval.tendsto.comp (period_growth_bounds.tendsto.prodMk_nhds continuousAt_snd.tendsto)).prodMk_nhds continuousAt_snd.tendsto
  have com_109 : Tendsto (fun z : E k × (Z s).M => c₀ z.2) (𝓝 (s, x)) (𝓝 (c₀ x)) :=
    (c₀.continuousAt hx).tendsto.comp continuousAt_snd.tendsto
  have shifted_commutator_sandwich_eq_zero : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    com_109.prodMk_nhds continuousAt_fst.tendsto
  have mul_106 : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, s)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    com_109.prodMk_nhds tendsto_const_nhds
  have ci : Continuous fun q : E N × E N => matrix_family_bilinear_form q.1 q.2 := by
    unfold matrix_family_bilinear_form
    fun_prop
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ᶠ z : E k × (Z s).M in 𝓝 (s, x), ∀ i,
      matrix_family_bilinear_form (T i (Q (φ (c₀ z.2, s), s), s)) (T i (Q (φ (c₀ z.2, z.1), z.1), z.1)) ≠ 0 :=
    eventually_all.2 fun i => ((ci.tendsto _).comp (((hT i).1.tendsto.comp (nat_matrix_to_real.comp mul_106)).prodMk_nhds
      ((hT i).1.tendsto.comp (nat_matrix_to_real.comp shifted_commutator_sandwich_eq_zero)))).eventually_ne (hT i).2
  filter_upwards [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, (nat_matrix_to_real.comp shifted_commutator_sandwich_eq_zero).eventually ev, (nat_matrix_to_real.comp mul_106).eventually ev, shifted_commutator_sandwich_eq_zero.eventually (m.isOpen.mem_nhds hA),
    mul_106.eventually (m.isOpen.mem_nhds hA), continuousAt_snd.tendsto.eventually (c₀.open_source.mem_nhds hx)]
    with z a evr_100 blm_100 d1 d2 hz ht i
  obtain ⟨p1, bracket_quadratic_form_le⟩ := field_range_le_of_ratios_generate m ⟨z.1, ht⟩ hz d1
  obtain ⟨p2, definable_formula_exists_arrays⟩ := field_range_le_of_ratios_generate m ⟨s, hs⟩ hz d2
  rw [hΦ] at definable_formula_exists_arrays
  have f1 : e z.1 i (Φ ⟨z.1, ht⟩ z.2) = _ := evr_100 ht p1 _ i bracket_quadratic_form_le
  have f2 : e s i z.2 = _ := blm_100 hs p2 _ i definable_formula_exists_arrays
  rw [f1, f2]
  exact tr _ _ (a i)

end ProjectiveVarieties_1.centralizes_rational_vector.ContinuousEvaluation
