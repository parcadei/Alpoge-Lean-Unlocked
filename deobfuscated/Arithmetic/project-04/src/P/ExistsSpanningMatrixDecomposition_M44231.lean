module
public import P.ExistsAlgClosedValuationExtension_M83298
public import P.LinearIndependentOfDualDerivations_M41302
public import P.IntegralExtensionPrinciple_M51805

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime.analytic_coefficient_growth
open Module Filter w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime

theorem derivation_span_vanishes_on_subfield {K ι : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K}
    {v : ι → Derivation ℚ K K} (wed_100 : ∀ a, ∀ x ∈ κ, v a x = 0) {E : Derivation ℚ K K}
    (hE : E ∈ Submodule.span K (Set.range v)) : ∀ x ∈ κ, E x = 0 := by
  intro x hx
  induction hE using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact wed_100 a x hx
  | zero => exact Derivation.zero_apply x
  | add y z _ _ hy hz => rw [Derivation.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [Derivation.smul_apply, hy, smul_zero]

theorem derivation_mem_span_of_vanishes (expansion : arithmetic_field_extension_condition) {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {E : Derivation ℚ X.K X.K}
    (hE : ∀ x ∈ X.κ, E x = 0) : E ∈ Submodule.span X.K (Set.range X.D) := by
  rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ E hE]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem derivation_embedding_chain_rule {𝒮 : SmoothHomogeneousPresentation} (X X' : MonicPolynomialSystem 𝒮) (j : X.K →+* X'.K) (hj : ∀ x, X'.ι (j x) = X.ι x)
    (E : Derivation ℚ X'.K X'.K) (hE : ∀ x ∈ X'.κ, E x = 0) (x : X.K) :
    E (j x) = ∑ l, E (j (X.T l)) * j (X.D l x) := by
  letI : Algebra X.K X'.K := j.toAlgebra
  let f : X.K →ₗ[ℚ] X'.K := E.toLinearMap.comp j.toRatAlgHom.toLinearMap -
    ∑ l, E (j (X.T l)) • j.toRatAlgHom.toLinearMap.comp (X.D l).toLinearMap
  have hf : ∀ y, f y = E (j y) - ∑ l, E (j (X.T l)) * j (X.D l y) := fun y => by simp [f]
  let F : Derivation ℚ X.K X'.K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul, Derivation.leibniz]
    have hs : ∑ l, E (j (X.T l)) * j (X.D l (a * b)) =
        j a * ∑ l, E (j (X.T l)) * j (X.D l b) + j b * ∑ l, E (j (X.T l)) * j (X.D l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := FieldExtensionData.integral_extension_principle X.K X.κ X'.K (Fin X.s) X.T X.basis F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ X.K X'.K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · have h_loc_10244 : j y ∈ X'.κ := (X'.mem_iff _).2 (by rw [hj]; exact (X.mem_iff y).1 hy)
    rw [hF0, hf, hE _ h_loc_10244]
    simp [X.vertical _ y hy]
  · rw [hF0, hf]
    simp [X.dual, apply_ite, Finset.sum_ite_eq']

theorem independent_derivations_bound (expansion : arithmetic_field_extension_condition) {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {K' : Type} [Field K']
    (j : X.K →+* K') {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K)
    (hu : LinearIndependent X.K u) (hκ : ∀ k, ∀ x ∈ X.κ, u k x = 0)
    (hlo_136 : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range X.D)) (g : κ → K')
    (hg : ∀ x, ∑ k, g k * j (u k x) = 0) : g = 0 := by
  have hD : ∀ l, ∃ c : κ → X.K, ∑ k, c k • u k = X.D l := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, hlo_136]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose F hF using hD
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ k, u k = ∑ m, u k (X.T m) • X.D m := fun k =>
    expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (u k) (hκ k)
  have key : ∀ k i, ∑ m, u k (X.T m) * F m i = if k = i then 1 else 0 := by
    intro k
    have h2 : ∑ i, (∑ m, u k (X.T m) * F m i) • u i = u k := by
      conv_rhs => rw [parabolic_lie_automorphism_exp_of_nilpotent_ad k]
      simp only [← hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h1 : ∑ i, ((∑ m, u k (X.T m) * F m i) - if k = i then 1 else 0) • u i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, h2, ite_smul]
    intro i
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h1 i)
  funext k
  calc g k = ∑ i, g i * j (∑ m, u i (X.T m) * F m k) := by simp [key, apply_ite j]
    _ = ∑ m, (∑ i, g i * j (u i (X.T m))) * j (F m k) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hg]

theorem exists_spanning_matrix_decomposition (expansion : arithmetic_field_extension_condition) {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (wed_100 : X.SeparatedBasisData v) :
    ∃ (μ : Type) (_ : Fintype μ) (d : μ → Derivation ℚ X.K X.K), IndependentTriple X (Sum.elim v d) ∧
      Submodule.span X.K (Set.range (Sum.elim v d)) = Submodule.span X.K (Set.range X.D) := by
  classical
  have hs : LinearIndepOn X.K id (Set.range v) := wed_100.2.linearIndepOn_id
  have hst : Set.range v ⊆ Set.range v ∪ Set.range X.D := Set.subset_union_left
  have hbt := hs.extend_subset hst
  have hvb := hs.subset_extend hst
  have denominator_mul_height_le_prod := hs.subset_span_extend hst
  have h_loc_3763 := hs.linearIndepOn_extend hst
  set b := hs.extend hst
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range X.D)).subset (Set.diff_subset.trans hbt)
  have h_loc_6324 : Set.range v ∪ Set.range X.D ⊆ Submodule.span X.K (Set.range X.D) := by
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · exact derivation_mem_span_of_vanishes expansion X (wed_100.1 a)
    · exact Submodule.subset_span ⟨l, rfl⟩
  let d : ↥(b \ Set.range v) → Derivation ℚ X.K X.K := fun x => x.1
  have hrange : b ⊆ Set.range (Sum.elim v d) := by
    intro y hy
    by_cases h : y ∈ Set.range v
    · obtain ⟨a, rfl⟩ := h
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨y, hy, h⟩, rfl⟩
  have hsub : Set.range (Sum.elim v d) ⊆ b := by
    rintro _ ⟨k | x, rfl⟩
    · exact hvb ⟨k, rfl⟩
    · exact x.2.1
  have hinj : Function.Injective (Sum.elim v d) := by
    rintro (a | x) (a' | x') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (wed_100.2.injective h)
    · exact absurd ⟨a, h⟩ x'.2.2
    · exact absurd ⟨a', h.symm⟩ x.2.2
    · exact congrArg _ (Subtype.ext h)
  have hli : LinearIndependent X.K (Sum.elim v d) :=
    h_loc_3763.comp (fun k => (⟨Sum.elim v d k, hsub ⟨k, rfl⟩⟩ : b)) fun k k' h => hinj (congrArg Subtype.val h)
  have hmem : ∀ k, Sum.elim v d k ∈ Submodule.span X.K (Set.range X.D) := fun k => h_loc_6324 (hbt (hsub ⟨k, rfl⟩))
  refine ⟨↥(b \ Set.range v), hfin.fintype, d,
    ⟨fun k => derivation_span_vanishes_on_subfield X.vertical (hmem k), hli⟩, le_antisymm ?_ ?_⟩
  · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hmem k)
  · rw [Submodule.span_le]
    intro y hy
    exact Submodule.span_mono hrange (denominator_mul_height_le_prod (Or.inr hy))

theorem derivation_extension_of_separated_basis (expansion : arithmetic_field_extension_condition) {𝒮 : SmoothHomogeneousPresentation} {X X' : MonicPolynomialSystem 𝒮} {j : X.K →+* X'.K}
    {r r' : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {v' : Fin r' → Derivation ℚ X'.K X'.K} (hv' : X'.SeparatedBasisData v')
    (hP : DerivationExtensionCriterion X X' j v (Submodule.span X'.K (Set.range v'))) {μ : Type} [Fintype μ]
    {d : μ → Derivation ℚ X.K X.K} (hu : IndependentTriple X (Sum.elim v d))
    (hlo_136 : Submodule.span X.K (Set.range (Sum.elim v d)) = Submodule.span X.K (Set.range X.D))
    {d' : μ → Derivation ℚ X'.K X'.K} (h_mem_589 : ∀ x, ∀ y ∈ X'.κ, d' x y = 0) (hd' : ∀ x y, d' x (j y) = j (d x y)) :
    IndependentTriple X' (Sum.elim v' d') ∧
      Submodule.span X'.K (Set.range (Sum.elim v' d')) = Submodule.span X'.K (Set.range X'.D) := by
  classical
  have hC : ∀ a', ∃ C : Fin r → X'.K, ∀ y, v' a' (j y) = ∑ a, C a * j (v a y) := fun a' =>
    ((hP.mem_iff (v' a')).1 (Submodule.subset_span ⟨a', rfl⟩)).2
  choose C hC using hC
  have h_loc_5765 : ∀ k, ∀ y ∈ X'.κ, Sum.elim v' d' k y = 0 := by
    rintro (a | x)
    · exact hv'.1 a
    · exact h_mem_589 x
  have h_le_862 : Submodule.span X'.K (Set.range v') ≤ Submodule.span X'.K (Set.range (Sum.elim v' d')) :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨.inl a, rfl⟩)
  have h_mem_2480 : ∀ x, d' x ∈ Submodule.span X'.K (Set.range (Sum.elim v' d')) := fun x =>
    Submodule.subset_span ⟨.inr x, rfl⟩
  refine ⟨⟨h_loc_5765, ?_⟩, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : ∑ a, g (.inl a) • v' a + ∑ x, g (.inr x) • d' x = 0 := by
      simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hg
    have hG : (Sum.elim (fun a => ∑ a', g (.inl a') * C a' a) fun x => g (.inr x) : Fin r ⊕ μ → X'.K) = 0 := by
      refine independent_derivations_bound expansion X j _ hu.2 hu.1 hlo_136 _ fun y => ?_
      have h := congrArg (fun E : Derivation ℚ X'.K X'.K => E (j y)) hsplit
      simp only [Derivation.add_apply, finset_sum_derivations_apply_1, Derivation.smul_apply, smul_eq_mul, hC, hd',
        Derivation.zero_apply, Finset.mul_sum] at h
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact h
    intro k
    rcases k with a' | x
    · have hx : ∀ x, g (.inr x) = 0 := fun x => congrFun hG (.inr x)
      simp only [hx, zero_smul, Finset.sum_const_zero, add_zero] at hsplit
      exact Fintype.linearIndependent_iff.1 hv'.2 _ hsplit a'
    · exact congrFun hG (.inr x)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact derivation_mem_span_of_vanishes expansion X' (h_loc_5765 k)
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hF : ∀ l, ∃ c : Fin r ⊕ μ → X.K, ∑ k, c k • Sum.elim v d k = X.D l := fun l => by
      rw [← Submodule.mem_span_range_iff_exists_fun, hlo_136]
      exact Submodule.subset_span ⟨l, rfl⟩
    choose F hF using hF
    have hE : ∀ y ∈ X'.κ, X'.D m y = 0 := X'.vertical m
    let G : Fin r ⊕ μ → X'.K := fun k => ∑ l, X'.D m (j (X.T l)) * j (F l k)
    have h_loc_1884 : ∀ y, X'.D m (j y) = ∑ k, G k * j (Sum.elim v d k y) := fun y => by
      rw [derivation_embedding_chain_rule X X' j hP.comp _ hE y]
      simp only [← hF, finset_sum_derivations_apply_1, Derivation.smul_apply, smul_eq_mul, map_sum, map_mul,
        Finset.mul_sum, G, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hz : X'.D m - ∑ x, G (.inr x) • d' x ∈ Submodule.span X'.K (Set.range v') := by
      refine (hP.mem_iff _).2 ⟨fun y hy => ?_, fun a => G (.inl a), fun y => ?_⟩
      · simp [finset_sum_derivations_apply_1, hE y hy, h_mem_589 _ y hy]
      · rw [Derivation.sub_apply, finset_sum_derivations_apply_1, h_loc_1884, Fintype.sum_sum_type]
        simp [Derivation.smul_apply, hd']
    have h : X'.D m - ∑ x, G (.inr x) • d' x + ∑ x, G (.inr x) • d' x ∈
        Submodule.span X'.K (Set.range (Sum.elim v' d')) :=
      Submodule.add_mem _ (h_le_862 hz) (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ (G (.inr x)) (h_mem_2480 x))
    simpa using h

theorem finite_support_log_combination {p q : Option Nat.Primes → ℝ} (hp : ∀ w, 0 < p w) (hq : ∀ w, 0 < q w)
    (hpf : (Function.support fun w => Real.log (p w)).Finite)
    (hqf : (Function.support fun w => Real.log (q w)).Finite) :
    (Function.support fun w => Real.log (p w * q w)).Finite ∧
      ∑ᶠ w, Real.log (p w * q w) = ∑ᶠ w, Real.log (p w) + ∑ᶠ w, Real.log (q w) := by
  have h : (fun w => Real.log (p w * q w)) = fun w => Real.log (p w) + Real.log (q w) :=
    funext fun w => Real.log_mul (hp w).ne' (hq w).ne'
  rw [h]
  exact ⟨(hpf.union hqf).subset (Function.support_add _ _), finsum_add_distrib hpf hqf⟩

theorem eventually_finite_support_comparison {l : Filter ℕ} {J : ℕ → ℝ} {p q : ℕ → Option Nat.Primes → ℝ} {x y : ℝ}
    (hp : ∀ᶠ i in l, (∀ w, 0 < p i w) ∧ (Function.support fun w => Real.log (p i w)).Finite)
    (hq : ∀ᶠ i in l, (∀ w, 0 < q i w) ∧ (Function.support fun w => Real.log (q i w)).Finite)
    (hpx : Tendsto (fun i => (∑ᶠ w, Real.log (p i w)) / J i) l (nhds x))
    (h_loc_14388 : Tendsto (fun i => (∑ᶠ w, Real.log (q i w)) / J i) l (nhds y)) :
    Tendsto (fun i => (∑ᶠ w, Real.log (p i w * q i w)) / J i) l (nhds (x + y)) := by
  refine (hpx.add h_loc_14388).congr' ?_
  filter_upwards [hp, hq] with i hpi h_mem_1918
  rw [(finite_support_log_combination hpi.1 h_mem_1918.1 hpi.2 h_mem_1918.2).2, add_div]

end w_arith.V.weighted_order_bound.is_surjective_mod_prime.analytic_coefficient_growth

namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Module Filter w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime.analytic_coefficient_growth

theorem prime_absolute_value_bound_holds : absolute_value_poly_condition_of_lift := by
  intro values analytic_family_specialization_1 expansion finite_submodule_data prime_absolute_value_condition_5 prime_abs_value_condition_1 quotient
  intro 𝒮 X X' j Φ Φ' r r' v v' hΦ h_analytic_55 h_mem_1097 wed_100 hv' hP
  classical
  have h_loc_17918 : X.SeparatedBasisData X.D := ((analytic_family_specialization_1 𝒮).2 X).1
  have h_loc_1571 : X'.SeparatedBasisData X'.D := ((analytic_family_specialization_1 𝒮).2 X').1
  obtain ⟨μ, _, d, hu, hlo_136⟩ := exists_spanning_matrix_decomposition expansion X wed_100
  obtain ⟨filtration_degree_additivity, h_loc_7224, hlift, -⟩ := finite_submodule_data 𝒮 X X' j X.s X.D hP.comp h_loc_17918
  have hlift' : ∀ x : μ, ∃ e ∈ filtration_degree_additivity, ∀ y, e (j y) = ∑ l, j (d x (X.T l)) * j (X.D l y) := fun x => hlift _
  choose d' h_arg_675 h_arg_2690 using hlift'
  have h_mem_589 : ∀ x, ∀ y ∈ X'.κ, d' x y = 0 := fun x => ((h_loc_7224.mem_iff _).1 (h_arg_675 x)).1
  have hd' : ∀ x y, d' x (j y) = j (d x y) := by
    intro x y
    rw [h_arg_2690]
    conv_rhs => rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i z hz => X.vertical i z hz, X.dual⟩ (d x)
      (hu.1 (.inr x))]
    simp [finset_sum_derivations_apply_1, Derivation.smul_apply, map_sum]
  obtain ⟨hu', h_loc_12334⟩ := derivation_extension_of_separated_basis expansion hv' hP hu hlo_136 h_mem_589 hd'
  have h_loc_10340 := prime_absolute_value_condition_5 𝒮 X Φ (Fin r ⊕ μ) (Sum.elim v d) X.s X.D hΦ hu h_loc_17918 hlo_136
  have h_loc_914 := prime_absolute_value_condition_5 𝒮 X Φ (Fin r) v r v hΦ wed_100 wed_100 rfl
  have h_loc_13412 := prime_absolute_value_condition_5 𝒮 X' Φ' (Fin r' ⊕ μ) (Sum.elim v' d') X'.s X'.D h_analytic_55 hu' h_loc_1571 h_loc_12334
  have h_loc_12484 := prime_absolute_value_condition_5 𝒮 X' Φ' (Fin r') v' r' v' h_analytic_55 hv' hv' rfl
  have hC : ∀ a', ∃ C : Fin r → X'.K, ∀ y, v' a' (j y) = ∑ a, C a * j (v a y) := fun a' =>
    ((hP.mem_iff (v' a')).1 (Submodule.subset_span ⟨a', rfl⟩)).2
  choose C hC using hC
  have hL : ∀ (f : X.K) a', X'.ι (v' a' (j f) / j f) = ∑ a, X.ι (v a f / f) * X'.ι (C a' a) := by
    intro f a'
    rw [hC, Finset.sum_div, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_assoc, ← map_div₀, map_mul, hP.comp, mul_comm]
  have com_102 := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  have exi_115 : ∀ᶠ i in 𝒮.U, ∀ f : Φ, ∀ a', 𝒮.𝔸.val i (X'.ι (v' a' (j f) / j f)) =
      ∑ a, 𝒮.𝔸.val i (X.ι (v a f / f)) * 𝒮.𝔸.val i (X'.ι (C a' a)) := by
    refine Filter.eventually_all.2 fun f => Filter.eventually_all.2 fun a' => ?_
    filter_upwards [com_102.2.2.2.2.2.1 (Fin r) Finset.univ fun a => X.ι (v a f / f) * X'.ι (C a' a),
      Filter.eventually_all.2 fun a => 𝒮.𝔸.val_mul (X.ι (v a f / f)) (X'.ι (C a' a))] with i h1 h2
    rw [hL, h1.1]
    exact Finset.sum_congr rfl fun a _ => h2 a
  obtain ⟨N, hN⟩ := quotient Φ Φ' (Fin r) (Fin r') μ
  have hloc : ∀ᶠ i in 𝒮.U, ∀ w, 0 < hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X (Sum.elim v d)) i w) →
      0 < hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X' Φ' (derivation_coordinates X' (Sum.elim v' d')) i w) →
      hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X (Sum.elim v d)) i w) * hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X' Φ' (derivation_coordinates X' v') i w) ≤
        etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N * (hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X' Φ' (derivation_coordinates X' (Sum.elim v' d')) i w) *
          hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w)) := by
    filter_upwards [exi_115] with i hi w h1 h2
    have hA : ∀ f, X'.parametrization_support_condition i w (j f) ↔ X.parametrization_support_condition i w f := fun f => by simp only [MonicPolynomialSystem.parametrization_support_condition, hP.comp]
    refine hN ℚ (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X (Sum.elim v d)) i w) (exists_complementary_rank_minor X' Φ' (derivation_coordinates X' (Sum.elim v' d')) i w)
      (fun f => ⟨j f, h_mem_1097 f f.2⟩) (fun a a' => 𝒮.𝔸.val i (X'.ι (C a' a))) h1 h2 (fun f a' => ?_) (fun f x => ?_)
    · simp only [exists_complementary_rank_minor, derivation_coordinates, Sum.elim_inl]
      by_cases h : X.parametrization_support_condition i w f
      · rw [if_pos ((hA f).2 h)]
        simp only [if_pos h]
        exact hi f a'
      · rw [if_neg (mt (hA f).1 h)]
        simp [if_neg h]
    · simp only [exists_complementary_rank_minor, derivation_coordinates, Sum.elim_inr, hd', ← map_div₀, hP.comp]
      by_cases h : X.parametrization_support_condition i w f
      · rw [if_pos ((hA f).2 h), if_pos h]
      · rw [if_neg (mt (hA f).1 h), if_neg h]
  have hsum := prime_abs_value_condition_1 𝒮
    (fun i w => hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X (Sum.elim v d)) i w) *
      hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X' Φ' (derivation_coordinates X' v') i w))
    (fun i w => hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X' Φ' (derivation_coordinates X' (Sum.elim v' d')) i w) *
      hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ (derivation_coordinates X v) i w))
    (X.compact_chart_density_gluing Φ (X.derivation_eval_quotient X.D) + X'.compact_chart_density_gluing Φ' (X'.derivation_eval_quotient v')) (X'.compact_chart_density_gluing Φ' (X'.derivation_eval_quotient X'.D) + X.compact_chart_density_gluing Φ (X.derivation_eval_quotient v)) 0 N 0 1
    one_ne_zero ?_ (eventually_finite_support_comparison h_loc_10340.1 h_loc_12484.1 h_loc_10340.2 h_loc_12484.2) (eventually_finite_support_comparison h_loc_13412.1 h_loc_914.1 h_loc_13412.2 h_loc_914.2)
  · simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    unfold MonicPolynomialSystem.exists_large_parameter_threshold
    linarith
  · filter_upwards [h_loc_10340.1, h_loc_914.1, h_loc_13412.1, h_loc_12484.1, hloc, 𝒮.𝔸.val_one] with i h1 h2 h3 h4 h5 abv_100
    refine ⟨(finite_support_log_combination h1.1 h4.1 h1.2 h4.2).1, (finite_support_log_combination h3.1 h2.1 h3.2 h2.2).1,
      fun w => ⟨mul_pos (h1.1 w) (h4.1 w), mul_pos (h3.1 w) (h2.1 w), ?_⟩⟩
    have habs : rational_place_norm w (𝒮.𝔸.val i 1) = 1 := by
      rw [abv_100]
      cases w <;> simp [rational_place_norm]
    rw [habs, one_mul, pow_zero, mul_one]
    exact h5 w (h1.1 w) (h3.1 w)

theorem prime_absolute_value_formula : local_prime_absolute_condition := by
  intro scaled_span_pow_mul_mem 𝒮 X Φ Φ' r v hΦ h_analytic_55 hsub wed_100
  refine scaled_span_pow_mul_mem 𝒮 X X (RingHom.id X.K) Φ Φ' r r v v hΦ h_analytic_55 (fun f hf => hsub hf) wed_100 wed_100 ⟨fun x => rfl, fun u => ?_⟩
  constructor
  · intro hu
    refine ⟨derivation_span_vanishes_on_subfield wed_100.1 hu, ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hu
    exact ⟨c, fun x => by simp [finset_sum_derivations_apply_1]⟩
  · rintro ⟨-, c, hc⟩
    have hu : u = ∑ a, c a • v a := by
      ext x
      have hx := hc x
      simp only [RingHom.id_apply] at hx
      simp [hx, finset_sum_derivations_apply_1]
    rw [hu]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end w_arith.V.weighted_order_bound.is_surjective_mod_prime
