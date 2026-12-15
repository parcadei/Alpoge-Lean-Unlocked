import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace AdditiveSubmodule

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

private def is_admissible_endomorphism (x : Module.End k V) : Prop := FiniteDimensional k (LinearMap.range x)

private theorem is_admissible_endomorphism.height_one_mul_of_valuation_le_one {x y : Module.End k V} (hy : is_admissible_endomorphism y) : is_admissible_endomorphism (x * y) := by
  unfold is_admissible_endomorphism at *
  rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  infer_instance

private theorem is_admissible_endomorphism.weighted_homogeneous_pair_rule {x y : Module.End k V} (hx : is_admissible_endomorphism x) : is_admissible_endomorphism (x * y) := by
  unfold is_admissible_endomorphism at *
  rw [Module.End.mul_eq_comp]
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range y x)

private theorem is_admissible_endomorphism.add {x y : Module.End k V} (hx : is_admissible_endomorphism x) (hy : is_admissible_endomorphism y) :
    is_admissible_endomorphism (x + y) := by
  unfold is_admissible_endomorphism at *
  exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le x y)

private theorem is_admissible_endomorphism.exi_106 {x : Module.End k V} (hx : is_admissible_endomorphism x) : is_admissible_endomorphism (-x) := by
  unfold is_admissible_endomorphism at *
  rw [LinearMap.range_neg]
  exact hx

private theorem is_admissible_endomorphism.fg_adjoin_and_is_transcendence_basis {x y : Module.End k V} (hx : is_admissible_endomorphism x) (hy : is_admissible_endomorphism y) :
    is_admissible_endomorphism (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.exi_106

private theorem admissible_triple_composition {A W : Submodule k V} [FiniteDimensional k W] {z f q : Module.End k V}
    (hz : ∀ a ∈ A, z a = 0) (hq : ∀ v, q v ∈ A) (hf : ∀ a ∈ A, f a ∈ A ⊔ W) :
    is_admissible_endomorphism (z * f * q) := by
  unfold is_admissible_endomorphism
  apply Submodule.finiteDimensional_of_le (S₂ := W.map z)
  rintro _ ⟨v, rfl⟩
  obtain ⟨a, ha, w, hw, h⟩ := Submodule.mem_sup.1 (hf _ (hq v))
  refine ⟨w, hw, ?_⟩
  simp only [Module.End.mul_apply]
  rw [← h, map_add, hz a ha, zero_add]

private theorem endomorphism_scalar_eq_trace (hT : valuation_compatibility_3) {x : Module.End k V} (W : Submodule k V)
    [FiniteDimensional k W] (hx : LinearMap.range x ≤ W) :
    endomorphism_scalar x = LinearMap.trace k W
      (x.restrict (p := W) (q := W) (fun v _ => hx (LinearMap.mem_range_self x v))) :=
  (hT k V x W 1 (fun v _ => hx (LinearMap.mem_range_self x v)) inferInstance
    (fun v => by rw [pow_one]; exact hx (LinearMap.mem_range_self x v))).2

private theorem endomorphism_scalar_add (hT : valuation_compatibility_3) {x y : Module.End k V} (hx : is_admissible_endomorphism x) (hy : is_admissible_endomorphism y) :
    endomorphism_scalar (x + y) = endomorphism_scalar x + endomorphism_scalar y := by
  unfold is_admissible_endomorphism at hx hy
  have hxy : LinearMap.range (x + y) ≤ LinearMap.range x ⊔ LinearMap.range y :=
    LinearMap.range_add_le x y
  rw [endomorphism_scalar_eq_trace hT _ hxy, endomorphism_scalar_eq_trace hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_left,
    endomorphism_scalar_eq_trace hT (LinearMap.range x ⊔ LinearMap.range y) le_sup_right, ← map_add]
  rfl

private theorem endomorphism_scalar_neg (hT : valuation_compatibility_3) {x : Module.End k V} (hx : is_admissible_endomorphism x) :
    endomorphism_scalar (-x) = -endomorphism_scalar x := by
  unfold is_admissible_endomorphism at hx
  have hn : LinearMap.range (-x) ≤ LinearMap.range x := by rw [LinearMap.range_neg]
  rw [endomorphism_scalar_eq_trace hT _ hn, endomorphism_scalar_eq_trace hT (LinearMap.range x) le_rfl, ← map_neg]
  rfl

private theorem endomorphism_scalar_sub (hT : valuation_compatibility_3) {x y : Module.End k V} (hx : is_admissible_endomorphism x) (hy : is_admissible_endomorphism y) :
    endomorphism_scalar (x - y) = endomorphism_scalar x - endomorphism_scalar y := by
  rw [sub_eq_add_neg, endomorphism_scalar_add hT hx hy.exi_106, endomorphism_scalar_neg hT hy, ← sub_eq_add_neg]

private theorem endomorphism_scalar_mul_comm (hT : valuation_compatibility_3) {x y : Module.End k V} (hy : is_admissible_endomorphism y) :
    endomorphism_scalar (x * y) = endomorphism_scalar (y * x) := by
  unfold is_admissible_endomorphism at hy
  have h1 : LinearMap.range (x * y) ≤ LinearMap.range y ⊔ (LinearMap.range y).map x := by
    rw [Module.End.mul_eq_comp, LinearMap.range_comp]
    exact le_sup_right
  have h2 : LinearMap.range (y * x) ≤ LinearMap.range y := by
    rw [Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _
  rw [endomorphism_scalar_eq_trace hT _ h1, endomorphism_scalar_eq_trace hT _ h2]
  let Y : ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) →ₗ[k] ↥(LinearMap.range y) :=
    (y.domRestrict _).codRestrict _ (fun v => LinearMap.mem_range_self y v)
  let X : ↥(LinearMap.range y) →ₗ[k] ↥(LinearMap.range y ⊔ (LinearMap.range y).map x) :=
    (x.domRestrict _).codRestrict _ (fun v => Submodule.mem_sup_right (Submodule.mem_map_of_mem v.2))
  have e1 : (x * y).restrict (p := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (q := LinearMap.range y ⊔ (LinearMap.range y).map x)
      (fun v _ => h1 (LinearMap.mem_range_self (x * y) v)) = X ∘ₗ Y := rfl
  have e2 : (y * x).restrict (p := LinearMap.range y) (q := LinearMap.range y)
      (fun v _ => h2 (LinearMap.mem_range_self (y * x) v)) = Y ∘ₗ X := rfl
  rw [e1, e2, LinearMap.trace_comp_comm']

private theorem admissible_commutator_scalar_zero (hT : valuation_compatibility_3) {x y : Module.End k V}
    (h : is_admissible_endomorphism x ∨ is_admissible_endomorphism y) :
    is_admissible_endomorphism (x * y - y * x) ∧ endomorphism_scalar (x * y - y * x) = 0 := by
  rcases h with hx | hy
  · refine ⟨hx.weighted_homogeneous_pair_rule.fg_adjoin_and_is_transcendence_basis hx.height_one_mul_of_valuation_le_one, ?_⟩
    rw [endomorphism_scalar_sub hT hx.weighted_homogeneous_pair_rule hx.height_one_mul_of_valuation_le_one, endomorphism_scalar_mul_comm hT (x := y) hx, sub_self]
  · refine ⟨hy.height_one_mul_of_valuation_le_one.fg_adjoin_and_is_transcendence_basis hy.weighted_homogeneous_pair_rule, ?_⟩
    rw [endomorphism_scalar_sub hT hy.height_one_mul_of_valuation_le_one hy.weighted_homogeneous_pair_rule, endomorphism_scalar_mul_comm hT hy, sub_self]

private theorem endomorphism_scalar_mul_projection (hT : valuation_compatibility_3) {A : Submodule k V} {p φ : Module.End k V}
    (hpid : ∀ v ∈ A, p v = v) (hφA : ∀ v, φ v ∈ A) (hr : is_admissible_endomorphism (φ * p)) :
    endomorphism_condition_1 φ ∧ endomorphism_scalar φ = endomorphism_scalar (φ * p) := by
  unfold is_admissible_endomorphism at hr
  have hme_110 : ∀ u ∈ LinearMap.range (φ * p), u ∈ A := by
    rintro _ ⟨v, rfl⟩
    exact hφA _
  have h_loc_11616 : ∀ u ∈ LinearMap.range (φ * p), φ u ∈ LinearMap.range (φ * p) := fun u hu =>
    ⟨u, by rw [Module.End.mul_apply, hpid u (hme_110 u hu)]⟩
  have ten_101 : ∀ v, (φ ^ 2) v ∈ LinearMap.range (φ * p) := fun v =>
    ⟨φ v, by rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hpid _ (hφA v)]⟩
  obtain ⟨h1, h2⟩ := hT k V φ _ 2 h_loc_11616 hr ten_101
  refine ⟨h1, h2.trans ?_⟩
  rw [endomorphism_scalar_eq_trace hT (LinearMap.range (φ * p)) le_rfl]
  congr 1
  ext u
  simp only [LinearMap.restrict_apply, Module.End.mul_apply, hpid _ (hme_110 _ u.2)]

private theorem is_compl_inf_sup {A B X D : Submodule k V} (hX : IsCompl (A ⊓ B) X)
    (hD : IsCompl (A ⊔ B) D) : IsCompl A (B ⊓ X ⊔ D) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxA hxK
    obtain ⟨b, hb, d, hd, rfl⟩ := Submodule.mem_sup.1 hxK
    have h_mem_1747 : d ∈ A ⊔ B := by
      have : d = (b + d) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb.1)
    have has_matrix_derivative_at_ratio : d = 0 := Submodule.disjoint_def.1 hD.disjoint d h_mem_1747 hd
    subst has_matrix_derivative_at_ratio
    rw [add_zero] at hxA ⊢
    exact Submodule.disjoint_def.1 hX.disjoint b ⟨hxA, hb.1⟩ hb.2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have wed_100 : v ∈ A ⊔ B ⊔ D := by rw [hD.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, d, hd, rfl⟩ := Submodule.mem_sup.1 wed_100
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    have hb' : b ∈ A ⊓ B ⊔ X := by rw [hX.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨c, hc, x, hx, rfl⟩ := Submodule.mem_sup.1 hb'
    have hxB : x ∈ B := by
      have : x = (c + x) - c := by abel
      rw [this]
      exact Submodule.sub_mem _ hb hc.2
    have : a + (c + x) + d = (a + c) + (x + d) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.add_mem _ ha hc.1)
      (Submodule.add_mem_sup ⟨hxB, hx⟩ hd)

private theorem exists_admissible_projection_pair (A B : Submodule k V) [FiniteDimensional k ↥(A ⊓ B)]
    [FiniteDimensional k (V ⧸ (A ⊔ B))] :
    ∃ e t : Module.End k V, (∀ v, e v ∈ A) ∧ (∀ v ∈ A, e v = v) ∧ (∀ v, t v ∈ B) ∧
      (∀ v ∈ B, t v = v) ∧ is_admissible_endomorphism (e + t - 1) := by
  obtain ⟨X, hX⟩ := Submodule.exists_isCompl (A ⊓ B)
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hA : IsCompl A (B ⊓ X ⊔ D) := is_compl_inf_sup hX hD
  have hB : IsCompl B (A ⊓ X ⊔ D) :=
    is_compl_inf_sup (by rwa [inf_comm]) (by rwa [sup_comm])
  have : FiniteDimensional k D :=
    LinearEquiv.finiteDimensional (Submodule.quotientEquivOfIsCompl _ _ hD)
  refine ⟨Submodule.projection A _ hA, Submodule.projection B _ hB,
    Submodule.projection_apply_mem hA, fun v wed_100 => Submodule.projection_apply_left hA ⟨v, wed_100⟩,
    Submodule.projection_apply_mem hB, fun v wed_100 => Submodule.projection_apply_left hB ⟨v, wed_100⟩, ?_⟩
  unfold is_admissible_endomorphism
  apply Submodule.finiteDimensional_of_le (S₂ := A ⊓ B ⊔ D)
  rintro _ ⟨v, rfl⟩
  have wed_100 := Submodule.projection_add_projection_eq_self hA v
  have hK := Submodule.projection_apply_mem hA.symm v
  have ha := Submodule.projection_apply_mem hA v
  obtain ⟨b, hb, d, hd, noe_100⟩ := Submodule.mem_sup.1 hK
  have ha' : Submodule.projection A _ hA v ∈ A ⊓ B ⊔ X := by
    rw [hX.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨c, hc, x, hx, hcx⟩ := Submodule.mem_sup.1 ha'
  have hxA : x ∈ A := by
    have : x = Submodule.projection A _ hA v - c := by rw [← hcx]; abel
    rw [this]
    exact Submodule.sub_mem _ ha hc.1
  have hvs : v = c + x + (b + d) := by rw [hcx, noe_100, wed_100]
  have htc : Submodule.projection B _ hB c = c := Submodule.projection_apply_left hB ⟨c, hc.2⟩
  have htx : Submodule.projection B _ hB x = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_left ⟨hxA, hx⟩)
  have denominator_mul_height_le_prod : Submodule.projection B _ hB b = b := Submodule.projection_apply_left hB ⟨b, hb.1⟩
  have htd : Submodule.projection B _ hB d = 0 :=
    (Submodule.projection_apply_eq_zero_iff hB).2 (Submodule.mem_sup_right hd)
  have com_102 : (Submodule.projection A _ hA + Submodule.projection B _ hB - 1) v = c - d := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply]
    rw [← hcx]
    conv_lhs => rw [hvs]
    rw [map_add, map_add, map_add, htc, htx, denominator_mul_height_le_prod, htd]
    abel
  rw [com_102]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left hc) (Submodule.mem_sup_right hd)

private theorem admissible_commutator_and_scalar (hT : valuation_compatibility_3) {e t f g : Module.End k V}
    (hfg : f * g = g * f) (htf : t * f * t = f * t) (polynomial_growth_of_matrix_bounds : t * g * t = g * t)
    (hε : is_admissible_endomorphism (e + t - 1)) :
    is_admissible_endomorphism (e * f * e * g - e * g * e * f) ∧ endomorphism_scalar (e * f * e * g - e * g * e * f) = 0 := by
  have expand : ∀ σ ε : Module.End k V,
      (σ + ε) * f * (σ + ε) * g - (σ + ε) * g * (σ + ε) * f =
        (σ * f * σ * g - σ * g * σ * f) + ((σ * f) * (ε * g) - (ε * g) * (σ * f)) +
          ((σ * g) * (ε * f) - (ε * f) * (σ * g)) * (-1) + ((ε * f) * (ε * g) - (ε * g) * (ε * f)) := by
    intro σ ε
    noncomm_ring
  have house_zero_2 : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f = 0 := by
    have h : (1 - t) * f * (1 - t) * g - (1 - t) * g * (1 - t) * f =
        (1 - t) * (f * g - g * f) - (f * t - t * f * t) * g + (g * t - t * g * t) * f := by
      noncomm_ring
    rw [h, hfg, htf, polynomial_growth_of_matrix_bounds]
    simp
  have he : e = (1 - t) + (e + t - 1) := by abel
  have hφ := expand (1 - t) (e + t - 1)
  rw [← he, house_zero_2, zero_add] at hφ
  rw [hφ]
  obtain ⟨r1, t1⟩ := admissible_commutator_scalar_zero hT (x := (1 - t) * f) (y := (e + t - 1) * g)
    (Or.inr hε.weighted_homogeneous_pair_rule)
  obtain ⟨r2, t2⟩ := admissible_commutator_scalar_zero hT (x := (1 - t) * g) (y := (e + t - 1) * f)
    (Or.inr hε.weighted_homogeneous_pair_rule)
  obtain ⟨add_le_mul_add_div, matrix_submodule_bound_combined⟩ := admissible_commutator_scalar_zero hT (x := (e + t - 1) * f) (y := (e + t - 1) * g)
    (Or.inr hε.weighted_homogeneous_pair_rule)
  refine ⟨(r1.add r2.weighted_homogeneous_pair_rule).add add_le_mul_add_div, ?_⟩
  rw [endomorphism_scalar_add hT (r1.add r2.weighted_homogeneous_pair_rule) add_le_mul_add_div, endomorphism_scalar_add hT r1 r2.weighted_homogeneous_pair_rule, mul_neg_one,
    endomorphism_scalar_neg hT r2, t1, t2, matrix_submodule_bound_combined]
  simp

private theorem endomorphism_scalar_of_commutator (hT : valuation_compatibility_3) {p e f g : Module.End k V}
    (hee : e * e = e) (hep : e * p = p)
    (transformed_vector_eigenvalue : is_admissible_endomorphism ((p - e) * f * e)) (con_105 : is_admissible_endomorphism ((p - e) * g * e))
    (h_loc_1601 : is_admissible_endomorphism (e * f * e * g - e * g * e * f)) :
    endomorphism_scalar ((p * f * p * g - p * g * p * f) * e) = endomorphism_scalar (e * f * e * g - e * g * e * f) := by
  have hee' : ∀ x, e * (e * x) = e * x := fun x => by rw [← mul_assoc, hee]
  have hed : e * (p - e) = p - e := by rw [mul_sub, hep, hee]
  have h_lt_246 : ∀ x, e * ((p - e) * x) = (p - e) * x := fun x => by rw [← mul_assoc, hed]
  have split : (p * f * p * g - p * g * p * f) * e =
      (e * f * e * g - e * g * e * f) * e +
        ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) +
        (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) +
        ((p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e) := by
    noncomm_ring
  have h_loc_10402 : is_admissible_endomorphism ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) :=
    con_105.height_one_mul_of_valuation_le_one.fg_adjoin_and_is_transcendence_basis con_105.weighted_homogeneous_pair_rule
  have c1 : endomorphism_scalar ((e * f) * ((p - e) * g * e) - ((p - e) * g * e) * (f * e)) = 0 := by
    rw [endomorphism_scalar_sub hT con_105.height_one_mul_of_valuation_le_one con_105.weighted_homogeneous_pair_rule, endomorphism_scalar_mul_comm hT con_105,
      ← endomorphism_scalar_mul_comm hT (x := f * e) con_105]
    have h1 : (p - e) * g * e * (e * f) = (p - e) * g * e * f := by simp only [mul_assoc, hee']
    have h2 : f * e * ((p - e) * g * e) = f * ((p - e) * g * e) := by simp only [mul_assoc, h_lt_246]
    rw [h1, h2, endomorphism_scalar_mul_comm hT con_105, sub_self]
  have h_loc_13372 : is_admissible_endomorphism (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) :=
    transformed_vector_eigenvalue.weighted_homogeneous_pair_rule.fg_adjoin_and_is_transcendence_basis transformed_vector_eigenvalue.height_one_mul_of_valuation_le_one
  have c2 : endomorphism_scalar (((p - e) * f * e) * (g * e) - (e * g) * ((p - e) * f * e)) = 0 := by
    rw [endomorphism_scalar_sub hT transformed_vector_eigenvalue.weighted_homogeneous_pair_rule transformed_vector_eigenvalue.height_one_mul_of_valuation_le_one, endomorphism_scalar_mul_comm hT (x := e * g) transformed_vector_eigenvalue,
      ← endomorphism_scalar_mul_comm hT (x := g * e) transformed_vector_eigenvalue]
    have h1 : (p - e) * f * e * (e * g) = (p - e) * f * e * g := by simp only [mul_assoc, hee']
    have h2 : g * e * ((p - e) * f * e) = g * ((p - e) * f * e) := by simp only [mul_assoc, h_lt_246]
    rw [h1, h2, endomorphism_scalar_mul_comm hT transformed_vector_eigenvalue, sub_self]
  have h3 : (p - e) * f * (p - e) * g * e - (p - e) * g * (p - e) * f * e =
      ((p - e) * f * e) * ((p - e) * g * e) - ((p - e) * g * e) * ((p - e) * f * e) := by
    simp only [mul_assoc, h_lt_246]
  obtain ⟨h_loc_24601, curve_point_vanishing_of_fiber_hypotheses⟩ := admissible_commutator_scalar_zero hT (x := (p - e) * f * e)
    (y := (p - e) * g * e) (Or.inl transformed_vector_eigenvalue)
  rw [← h3] at h_loc_24601 curve_point_vanishing_of_fiber_hypotheses
  have h_loc_25112 : is_admissible_endomorphism ((e * f * e * g - e * g * e * f) * e) := h_loc_1601.weighted_homogeneous_pair_rule
  have c0 : endomorphism_scalar ((e * f * e * g - e * g * e * f) * e) = endomorphism_scalar (e * f * e * g - e * g * e * f) := by
    rw [← endomorphism_scalar_mul_comm hT h_loc_1601]
    congr 1
    simp only [mul_sub, mul_assoc, hee']
  rw [split, endomorphism_scalar_add hT ((h_loc_25112.add h_loc_10402).add h_loc_13372) h_loc_24601, endomorphism_scalar_add hT (h_loc_25112.add h_loc_10402) h_loc_13372,
    endomorphism_scalar_add hT h_loc_25112 h_loc_10402, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses]
  simp

end AdditiveSubmodule

open AdditiveSubmodule in
theorem additive_submodule_valuation_condition : valuation_extension_condition_112 := by
  intro hT k V _ _ _ A B p f g h_mem_2162 hpid _ _ hfB hgB hfg h_loc_18103 h_le_8422
  obtain ⟨CompatibleLieCongruences, _, hfA⟩ := h_loc_18103
  obtain ⟨analytic_shift_condition, _, hgA⟩ := h_le_8422
  have hfg' : f * g = g * f := hfg
  obtain ⟨e, t, h_mem_1801, h_arg_4694, h_loc_9423, h_arg_1214, hε⟩ := exists_admissible_projection_pair A B
  have hee : e * e = e := LinearMap.ext fun v => h_arg_4694 _ (h_mem_1801 v)
  have hpe : p * e = e := LinearMap.ext fun v => hpid _ (h_mem_1801 v)
  have hep : e * p = p := LinearMap.ext fun v => h_arg_4694 _ (h_mem_2162 v)
  have htf : t * f * t = f * t := LinearMap.ext fun v => h_arg_1214 _ (hfB _ (h_loc_9423 v))
  have polynomial_growth_of_matrix_bounds : t * g * t = g * t := LinearMap.ext fun v => h_arg_1214 _ (hgB _ (h_loc_9423 v))
  have hkp : ∀ a ∈ A, (1 - p) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, Module.End.one_apply, hpid a ha, sub_self]
  have entry_bound_and_exists_pullback : ∀ a ∈ A, (p - e) a = 0 := fun a ha => by
    rw [LinearMap.sub_apply, hpid a ha, h_arg_4694 a ha, sub_self]
  have cusp_norm_bounds : is_admissible_endomorphism ((1 - p) * f * p) := admissible_triple_composition hkp h_mem_2162 hfA
  have weierstrass_invariants_and_torsion_mem : is_admissible_endomorphism ((1 - p) * g * p) := admissible_triple_composition hkp h_mem_2162 hgA
  have transformed_vector_eigenvalue : is_admissible_endomorphism ((p - e) * f * e) := admissible_triple_composition entry_bound_and_exists_pullback h_mem_1801 hfA
  have con_105 : is_admissible_endomorphism ((p - e) * g * e) := admissible_triple_composition entry_bound_and_exists_pullback h_mem_1801 hgA
  have h_loc_20149 : is_admissible_endomorphism ((p * f * p * g - p * g * p * f) * p) := by
    have h : (p * f * p * g - p * g * p * f) * p =
        p * g * ((1 - p) * f * p) - p * f * ((1 - p) * g * p) + p * (f * g - g * f) * p := by
      noncomm_ring
    rw [h, hfg', sub_self, mul_zero, zero_mul, add_zero]
    exact cusp_norm_bounds.height_one_mul_of_valuation_le_one.fg_adjoin_and_is_transcendence_basis weierstrass_invariants_and_torsion_mem.height_one_mul_of_valuation_le_one
  have hφA : ∀ v, (p * f * p * g - p * g * p * f) v ∈ A := fun v => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    exact A.sub_mem (h_mem_2162 _) (h_mem_2162 _)
  show endomorphism_condition_1 (p * f * p * g - p * g * p * f) ∧ endomorphism_scalar (p * f * p * g - p * g * p * f) = 0
  obtain ⟨hfin, trace_bound_of_entry_bounds⟩ := endomorphism_scalar_mul_projection hT hpid hφA h_loc_20149
  refine ⟨hfin, ?_⟩
  have step : endomorphism_scalar ((p * f * p * g - p * g * p * f) * p) =
      endomorphism_scalar ((p * f * p * g - p * g * p * f) * e) := by
    rw [← hpe, ← mul_assoc, ← endomorphism_scalar_mul_comm hT (x := e) h_loc_20149]
    congr 1
    simp only [mul_sub, sub_mul, ← mul_assoc, hep]
  obtain ⟨h_loc_1601, house_zero_2⟩ := admissible_commutator_and_scalar hT hfg' htf polynomial_growth_of_matrix_bounds hε
  rw [trace_bound_of_entry_bounds, step, endomorphism_scalar_of_commutator hT hee hep transformed_vector_eigenvalue con_105 h_loc_1601, house_zero_2]

end w_arith.IntermediateFieldIndependence_2
