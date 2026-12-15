module
public import P.MapMemSpanRange_M42101
public import P.FiniteDerivationApply_M91697
public import P.MemAndValuationLtOneOfSpecialization_M31339
public import P.ExistsChartForParameterFiber_M04861

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace nonarchimedean_condition
open intermediate_field_criterion_3

theorem exists_linear_equations_for_span {E : Type} [Field E] {g m : ℕ} (e : Fin m → Fin g → E) :
    ∃ (p : ℕ) (lam : Fin p → Fin g → E), ∀ (L : Type) [Field L] [Algebra E L] (t : Fin g → L),
      (∀ i, ∑ a, lam i a • t a = 0) ↔ t ∈ Submodule.span L (Set.range fun j a => algebraMap E L (e j a)) := by
  classical
  obtain ⟨m', e', σ, lie_bracket_eq_zero_of_ne, -, hlo_136⟩ := IntegralExtensions_2.exists_laurent_spanning_family (Submodule.span E (Set.range e))
  refine ⟨g, fun i a => (if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0, fun L _ _ t => ?_⟩
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ (t : Fin g → L) (i : Fin g),
      ∑ a, ((if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0) • t a =
        t i - ∑ s, e' s i • t (σ s) := by
    intro t i
    simp only [sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have key : t = ∑ s, t (σ s) • fun a => algebraMap E L (e' s a) := by
      funext i
      have hi := ht i
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, sub_eq_zero] at hi
      rw [hi, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (map_mem_span_range_3 (lie_bracket_eq_zero_of_ne s))
  · intro i
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj := congrFun (hlo_136 (e j) (Submodule.subset_span ⟨j, rfl⟩)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      show algebraMap E L (e j i) - ∑ s, e' s i • algebraMap E L (e j (σ s)) = 0
      rw [sub_eq_zero, hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Algebra.smul_def, mul_comm]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm, hx, hy, add_zero]
    | smul c x _ hx =>
      have hc : ∀ s, e' s i • (c • x) (σ s) = c * (e' s i • x (σ s)) := fun s => by
        rw [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
      simp only [hc, ← Finset.mul_sum]
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, hx, mul_zero]

theorem valuation_subgroup_of_finite_generation (hIS : exists_valuation_subgroup) {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous_1 ρ) (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws)
    (E : Type) [Field E] [Algebra k E] (Γ : AddSubgroup (G.FieldValuedPoint E)) (hΓ : Γ.FG) :
    ∃ T : Finset E, ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) →
      ∀ γ ∈ Γ, ∀ x, HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility γ x → IntegralAt_1 ω.Λ O x := by
  classical
  obtain ⟨T₀, hT₀⟩ := hIS k r ι ρ hρ ω G
  obtain ⟨S, hS⟩ := hΓ
  have hch : ∀ P : G.FieldValuedPoint E, ∃ (o : Fin (r + 1)) (x : Fin (r + 1) → E), ω.projective_chart_condition_1 o x ∧ HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility P x :=
    fun P => HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ (P : ω.FieldValuedPoint E)
  choose option_equiv_left_rename_some definable_exists_of_reindexing hxc using hch
  refine ⟨T₀.image (algebraMap k E) ∪ S.biUnion fun P => Finset.univ.image (definable_exists_of_reindexing P), fun O hO γ hγ x hx => ?_⟩
  obtain ⟨H, hH⟩ := hT₀ E O fun t ht => hO _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  have hle : Γ ≤ H := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    refine (hH P (definable_exists_of_reindexing P) (hxc P).2).2 ⟨option_equiv_left_rename_some P, (hxc P).1.1, by rw [(hxc P).1.2.1]; exact one_ne_zero, fun l => ?_⟩
    rw [(hxc P).1.2.1, div_one]
    exact hO _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩))
  exact (hH γ x hx).1 (hle hγ)

end nonarchimedean_condition

open intermediate_number_field_condition_3 intermediate_field_criterion_3 nonarchimedean_condition

theorem nonarchimedean_condition_of_polynomials : nonarchimedean_condition := by
  intro hCK h_le_1328 hSI hIS hFG h_loc_9999 k _ _ r ι ρ hρ ω G hSp h_le_1259 _ E K _ _ _ _ _ _ _ o ξ h hξ Γ hΓ hd
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, h_le_3171⟩ := hCK k r ι ρ hρ ω hSp h_le_1259 E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have lie_bracket_eq_zero_of_ne : ∀ t, (∃ D, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ∧ derivation_coordinates_1 ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, homogeneous_pred⟩ := exists_linear_equations_for_span e
  have h_lt_1248 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D ∧ derivation_coordinates_1 ω o ξ D = t :=
    fun t ht => (lie_bracket_eq_zero_of_ne t).2 ((homogeneous_pred K t).1 ht)
  by_cases szp_100 : ∀ D' : Derivation E C C, D' = 0
  · have h_loc_5765 : ∀ D : Derivation E K K, derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := exists_scalar_preimage (C := C)
        (IntegralExtensions_2.is_algebraic_of_derivations_zero (K := C) (x := ⟨f, hf⟩) fun D' => by rw [szp_100 D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← lie_bracket_eq_zero_of_ne t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, h_loc_5765 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at szp_100
    obtain ⟨D', hD'⟩ := szp_100
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, h_le_3171 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← wed_100]
      exact hf v
    have h_loc_15940 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_1 a o ξ v = 0 := by
      intro v i
      have h_le_8635 : derivation_coordinate_condition_1 (derivation_coordinates_1 (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (homogeneous_pred K _).2 ((lie_bracket_eq_zero_of_ne _).1 ⟨_, h_le_8635, rfl⟩) i
    have h_loc_1113 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e) := by
      intro t ht
      have h1 := (homogeneous_pred E t).1 fun i => by simpa [smul_eq_mul] using ht i
      simpa using h1
    have exi_115 : ∀ j, ∃ v : Derivation C K K, ∀ a, ω.value_1 a o ξ v = algebraMap E K (e j a) := by
      intro j
      obtain ⟨D, hD, h_loc_18705⟩ := (lie_bracket_eq_zero_of_ne _).2 (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (C := C) D fun c => (hN' D).1 hD _ c.2
      refine ⟨v, fun a => ?_⟩
      rw [show (⇑v : K → K) = ⇑D from funext wed_100]
      exact (derivation_coordinates_apply ω o ξ D a).symm.trans (congrFun h_loc_18705 a)
    obtain ⟨N, n, o', y, hy, hcov⟩ := h_le_1328 k r ι ρ hρ ω G hSp h_le_1259 E C K o ξ h hξ hmax m p e lam h_loc_1113 h_loc_15940 exi_115
    obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
    set w : Derivation E C C → Fin p → C :=
      fun D i => (n j₀ : C)⁻¹ * ∑ a, lam i a • ω.value_1 a (o' j₀) (y j₀) D
    have hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C),
        (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, lam i a • ω.value_1 a o ξ D := by
      intro D D' hD i
      have h1 := (hy j₀).2.2 D D' hD i
      have form_nonneg_of_mem : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
      show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, lam i a • ω.value_1 a (o' j₀) (y j₀) D') = _
      rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ form_nonneg_of_mem]
    have h_loc_12968 : ∀ j (D' : Derivation E C C) i,
        ∑ a, lam i a • ω.value_1 a (o' j) (y j) D' = n j • w D' i := by
      intro j D' i
      apply (algebraMap C K).injective
      obtain ⟨D, hD⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (K := K) D'
      rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
    obtain ⟨F, h_diff_80, h_mem_2345⟩ := hFG k r ι ρ hρ ω G E Γ hΓ
    obtain ⟨F', h_arg_10262, -, h_loc_892⟩ := exists_joint_measure_of_steps ξ hξ (fun j l => algebraMap C K (y j l)) F h_diff_80
    obtain ⟨T₁, hT₁⟩ := valuation_subgroup_of_finite_generation hIS hρ ω G E Γ hΓ
    obtain ⟨T₂, hT₂⟩ := hSI r N ω.Λ E K (mem_and_valuation_lt_one_of_specialization ξ fun j l => algebraMap C K (y j l)) fun O hO hint => hcov O hO hint
    obtain ⟨q, hq, h_loc_22856⟩ := h_loc_9999 k r ι ρ hρ ω E C N p n o' (fun i => y i.1 i.2) lam w
      (fun j => ⟨(hy j).1, (hy j).2.1, h_loc_12968 j⟩) ⟨D', hD'⟩
      (fun _ h0 => derivation_eq_zero_of_vanish (w' := w) hN' h_lt_1248 one_pos hrel hSp h hξ h0)
      (fun _ hs => derivation_eq_zero_of_coordinates (w' := w) hN' h_lt_1248 one_pos hrel hSp h_le_1259 h hξ hs) F' h_arg_10262 (T₁ ∪ T₂)
    have h_loc_25116 : ∀ q₁ : MvPolynomial (Fin N × Fin (r + 1)) E,
        aeval (mem_and_valuation_lt_one_of_specialization ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
          algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
      intro q₁
      rw [aeval_rename, ← aeval_algebraMap_apply]
      rfl
    obtain ⟨q₀, hq₀, hx₀⟩ := h_loc_892 (rename (fun i => (some i.1, i.2)) q) (by
      rw [h_loc_25116]
      exact (map_ne_zero _).2 hq)
    obtain ⟨γ, hγ, x, hx, hxq, h_mem_1106⟩ := hd q₀ hq₀
    have hxo : x o = 1 := by
      have h1 := h_mem_1106 (X o - 1) (by simp [h.2.1])
      simpa [sub_eq_zero] using h1
    obtain ⟨x', h_arg_3895, h_loc_22620, h_arg_1702, h_arg_8578, h_loc_21336⟩ := hx₀ x (fun l => h_mem_2345 γ hγ x o hx hxo l) hxq h_mem_1106
    obtain ⟨O, h_loc_22810, hnot⟩ := h_loc_22856 (fun i => x' (some i.1, i.2)) (fun i => h_loc_22620 _)
      (fun q₁ hq₁ => by
        have h1 := h_arg_1702 (rename (fun i => (some i.1, i.2)) q₁) (by rw [h_loc_25116, hq₁, map_zero])
        rw [aeval_rename] at h1
        exact h1)
      (by
        rw [aeval_rename] at h_loc_21336
        exact h_loc_21336)
    have hint : IntegralAt_1 ω.Λ O x := hT₁ O (fun t ht => h_loc_22810 t (Finset.mem_union_left _ ht)) γ hγ x hx
    have hint' : IntegralAt_1 ω.Λ O fun l => x' (none, l) := by
      have h1 : (fun l => x' (none, l)) = x := funext h_arg_3895
      rw [h1]
      exact hint
    obtain ⟨j, hj⟩ := hT₂ x' h_arg_1702 h_arg_8578 O (fun t ht => h_loc_22810 t (Finset.mem_union_right _ ht)) hint'
    exact (hnot j hj).elim

end Corollaries_1.LogCotangent_1
