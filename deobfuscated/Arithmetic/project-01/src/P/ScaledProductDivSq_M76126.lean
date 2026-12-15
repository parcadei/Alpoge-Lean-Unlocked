import P.BlockNormalFormWitness_M01526
import P.EffectiveForm_M76620

private theorem exists_bounded_universal_equivalent_expression (t : ind_102.RingExpr) : ∃ s : int_106.RingExpr, s.exists_bounded_projection_code = t.exists_bounded_projection_code ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [ind_102.RingExpr.exists_bounded_projection_code, int_106.RingExpr.exists_bounded_projection_code, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [ind_102.RingExpr.exists_bounded_projection_code, int_106.RingExpr.exists_bounded_projection_code, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [ind_102.RingExpr.exists_bounded_projection_code, int_106.RingExpr.exists_bounded_projection_code, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [ind_102.RingExpr.exists_bounded_projection_code, int_106.RingExpr.exists_bounded_projection_code, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem exists_valuation_lift_preserving_saturation (φ : ind_102.FormalPointLift) : ∃ ψ : int_106.FormalPointLift, ψ.exists_bounded_projection_code = φ.exists_bounded_projection_code ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.IsSaturated_1 p v ↔ φ.IsSaturated_1 p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (exists_bounded_universal_equivalent_expression a) (exists_bounded_universal_equivalent_expression b)
    exact ⟨.eq a b, by simp only [ind_102.FormalPointLift.exists_bounded_projection_code, int_106.FormalPointLift.exists_bounded_projection_code, h, k],
      fun _ _ _ => by simp only [ind_102.FormalPointLift.IsSaturated_1, int_106.FormalPointLift.IsSaturated_1, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := exists_bounded_universal_equivalent_expression a
    exact ⟨.base a, by simp only [ind_102.FormalPointLift.exists_bounded_projection_code, int_106.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [ind_102.FormalPointLift.IsSaturated_1, int_106.FormalPointLift.IsSaturated_1, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := exists_bounded_universal_equivalent_expression a
    exact ⟨.int a, by simp only [ind_102.FormalPointLift.exists_bounded_projection_code, int_106.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [ind_102.FormalPointLift.IsSaturated_1, int_106.FormalPointLift.IsSaturated_1, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [ind_102.FormalPointLift.exists_bounded_projection_code, int_106.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [ind_102.FormalPointLift.IsSaturated_1, int_106.FormalPointLift.IsSaturated_1, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [ind_102.FormalPointLift.exists_bounded_projection_code, int_106.FormalPointLift.exists_bounded_projection_code, h, k],
      fun _ _ _ => by simp only [ind_102.FormalPointLift.IsSaturated_1, int_106.FormalPointLift.IsSaturated_1, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [ind_102.FormalPointLift.exists_bounded_projection_code, int_106.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [ind_102.FormalPointLift.IsSaturated_1, int_106.FormalPointLift.IsSaturated_1, h']⟩
  | exists_polynomial_lift_with_support l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.exists_polynomial_lift_with_support l a, by simp only [ind_102.FormalPointLift.exists_bounded_projection_code, int_106.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [ind_102.FormalPointLift.IsSaturated_1, int_106.FormalPointLift.IsSaturated_1, h']⟩

private theorem scaled_product_div_sq (t : int_106.RingExpr) : ∃ s : ind_102.RingExpr, s.exists_bounded_projection_code = t.exists_bounded_projection_code ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [int_106.RingExpr.exists_bounded_projection_code, ind_102.RingExpr.exists_bounded_projection_code, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [int_106.RingExpr.exists_bounded_projection_code, ind_102.RingExpr.exists_bounded_projection_code, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [int_106.RingExpr.exists_bounded_projection_code, ind_102.RingExpr.exists_bounded_projection_code, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [int_106.RingExpr.exists_bounded_projection_code, ind_102.RingExpr.exists_bounded_projection_code, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem exists_polynomial_lift_preserving_saturation (φ : int_106.FormalPointLift) : ∃ ψ : ind_102.FormalPointLift, ψ.exists_bounded_projection_code = φ.exists_bounded_projection_code ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.IsSaturated_1 p v ↔ φ.IsSaturated_1 p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (scaled_product_div_sq a) (scaled_product_div_sq b)
    exact ⟨.eq a b, by simp only [int_106.FormalPointLift.exists_bounded_projection_code, ind_102.FormalPointLift.exists_bounded_projection_code, h, k],
      fun _ _ _ => by simp only [int_106.FormalPointLift.IsSaturated_1, ind_102.FormalPointLift.IsSaturated_1, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := scaled_product_div_sq a
    exact ⟨.base a, by simp only [int_106.FormalPointLift.exists_bounded_projection_code, ind_102.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [int_106.FormalPointLift.IsSaturated_1, ind_102.FormalPointLift.IsSaturated_1, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := scaled_product_div_sq a
    exact ⟨.int a, by simp only [int_106.FormalPointLift.exists_bounded_projection_code, ind_102.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [int_106.FormalPointLift.IsSaturated_1, ind_102.FormalPointLift.IsSaturated_1, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [int_106.FormalPointLift.exists_bounded_projection_code, ind_102.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [int_106.FormalPointLift.IsSaturated_1, ind_102.FormalPointLift.IsSaturated_1, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [int_106.FormalPointLift.exists_bounded_projection_code, ind_102.FormalPointLift.exists_bounded_projection_code, h, k],
      fun _ _ _ => by simp only [int_106.FormalPointLift.IsSaturated_1, ind_102.FormalPointLift.IsSaturated_1, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [int_106.FormalPointLift.exists_bounded_projection_code, ind_102.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [int_106.FormalPointLift.IsSaturated_1, ind_102.FormalPointLift.IsSaturated_1, h']⟩
  | exists_polynomial_lift_with_support l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.exists_polynomial_lift_with_support l a, by simp only [int_106.FormalPointLift.exists_bounded_projection_code, ind_102.FormalPointLift.exists_bounded_projection_code, h],
      fun _ _ _ => by simp only [int_106.FormalPointLift.IsSaturated_1, ind_102.FormalPointLift.IsSaturated_1, h']⟩

theorem ind_102.EffectiveForm_1.computable_presentation_of_effective_form [Primcodable int_106.Alg_100] {e : int_106.MarkedSubalgebraFamily} (h : ind_102.EffectiveForm_1 e) : int_106.ComputableAlgebraicPresentation e :=
  ⟨h.add, h.mul, h.sat.of_eq fun _ => exists_congr fun _ =>
    ⟨fun ⟨φ, a, b⟩ => (exists_valuation_lift_preserving_saturation φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩,
      fun ⟨φ, a, b⟩ => (exists_polynomial_lift_preserving_saturation φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩⟩⟩
