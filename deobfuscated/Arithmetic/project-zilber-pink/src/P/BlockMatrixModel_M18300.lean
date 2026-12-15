import Mathlib
import P.IntegralDifferentialTensorLattice_M98769
import P.NormRangeLeFixed_M30070

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace FiniteGroupCounting_1

variable {A : Type*} [AddCommGroup A]

private structure BlockMatrixModel (X Y Z : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] where
  f : X →+ Y
  g : Y →+ Z
  hf : Function.Injective f
  hg : Function.Surjective g
  hfg : Function.Exact f g
  modular_divisibility : X →+ X
  RationalGradedStabilizer : X →+ X
  PB : Y →+ Y
  bounded_field_elements_2 : Y →+ Y
  joint_weight_filtration : Z →+ Z
  exists_recursive_index_condition : Z →+ Z
  semiring_polynomial : ∀ a, f (modular_divisibility a) = PB (f a)
  jet_eval : ∀ a, f (RationalGradedStabilizer a) = bounded_field_elements_2 (f a)
  stable_under_block_det : ∀ b, g (PB b) = joint_weight_filtration (g b)
  coordinate_valuation : ∀ b, g (bounded_field_elements_2 b) = exists_recursive_index_condition (g b)
  vanishes_on_family : ∀ b, PB (bounded_field_elements_2 b) = 0
  pullback_eq_zero : ∀ b, bounded_field_elements_2 (PB b) = 0

namespace BlockMatrixModel

private def swap {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) : BlockMatrixModel X Y Z where
  f := K.f
  g := K.g
  hf := K.hf
  hg := K.hg
  hfg := K.hfg
  modular_divisibility := K.RationalGradedStabilizer
  RationalGradedStabilizer := K.modular_divisibility
  PB := K.bounded_field_elements_2
  bounded_field_elements_2 := K.PB
  joint_weight_filtration := K.exists_recursive_index_condition
  exists_recursive_index_condition := K.joint_weight_filtration
  semiring_polynomial := K.jet_eval
  jet_eval := K.semiring_polynomial
  stable_under_block_det := K.coordinate_valuation
  coordinate_valuation := K.stable_under_block_det
  vanishes_on_family := K.pullback_eq_zero
  pullback_eq_zero := K.vanishes_on_family

private def modular_kernel_to_pullback {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) : K.modular_divisibility.ker →+ K.PB.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.f (x : X), by
    rw [AddMonoidHom.mem_ker, ← K.semiring_polynomial, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.f (x : X) y))

private def pullback_kernel_to_joint {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) : K.PB.ker →+ K.joint_weight_filtration.ker :=
  AddMonoidHom.mk' (fun x => ⟨K.g (x : Y), by
    rw [AddMonoidHom.mem_ker, ← K.stable_under_block_det, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩)
    (fun x y => Subtype.ext (map_add K.g (x : Y) y))

private def induced_homology_map {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) :
    (K.modular_divisibility.ker ⧸ K.RationalGradedStabilizer.range.addSubgroupOf K.modular_divisibility.ker) →+
      (K.PB.ker ⧸ K.bounded_field_elements_2.range.addSubgroupOf K.PB.ker) :=
  QuotientAddGroup.map _ _ K.modular_kernel_to_pullback (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.f a, by rw [← K.jet_eval, ha]; rfl⟩)

private def kernel_quotient_map {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) :
    (K.PB.ker ⧸ K.bounded_field_elements_2.range.addSubgroupOf K.PB.ker) →+
      (K.joint_weight_filtration.ker ⧸ K.exists_recursive_index_condition.range.addSubgroupOf K.joint_weight_filtration.ker) :=
  QuotientAddGroup.map _ _ K.pullback_kernel_to_joint (by
    intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨K.g a, by rw [← K.coordinate_valuation, ha]; rfl⟩)

private theorem exists_common_number_field {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) (c : K.joint_weight_filtration.ker) :
    ∃ p : X × Y, K.g p.2 = c ∧ K.f p.1 = K.PB p.2 := by
  obtain ⟨b, hb⟩ := K.hg c
  have h0 : K.g (K.PB b) = 0 := by rw [K.stable_under_block_det, hb, AddMonoidHom.mem_ker.mp c.2]
  obtain ⟨a, ha⟩ := (K.hfg (K.PB b)).mp h0
  exact ⟨(a, b), hb, ha⟩

private theorem mem_stabilizer_ker_of_eq {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) (a : X) (b : Y) (h : K.f a = K.PB b) :
    a ∈ K.RationalGradedStabilizer.ker := by
  rw [AddMonoidHom.mem_ker]
  apply K.hf
  rw [K.jet_eval, h, K.pullback_eq_zero, map_zero]

private theorem sub_mem_range_of_pullback {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) (a a' : X) (b b' : Y) (hb : K.g b = K.g b')
    (ha : K.f a = K.PB b) (ha' : K.f a' = K.PB b') : a - a' ∈ K.modular_divisibility.range := by
  have h0 : K.g (b - b') = 0 := by rw [map_sub, hb, sub_self]
  obtain ⟨x, hx⟩ := (K.hfg (b - b')).mp h0
  refine ⟨x, K.hf ?_⟩
  rw [K.semiring_polynomial, hx, map_sub, map_sub, ha, ha']

private noncomputable def connecting_quotient_map {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) (c : K.joint_weight_filtration.ker) :
    K.RationalGradedStabilizer.ker ⧸ K.modular_divisibility.range.addSubgroupOf K.RationalGradedStabilizer.ker :=
  QuotientAddGroup.mk ⟨(Classical.choose (K.exists_common_number_field c)).1,
    K.mem_stabilizer_ker_of_eq _ _ (Classical.choose_spec (K.exists_common_number_field c)).2⟩

private theorem quotient_map_eq_mk {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) (c : K.joint_weight_filtration.ker) (a : X) (b : Y) (hb : K.g b = c)
    (ha : K.f a = K.PB b) :
    K.connecting_quotient_map c = QuotientAddGroup.mk ⟨a, K.mem_stabilizer_ker_of_eq a b ha⟩ := by
  have hs := Classical.choose_spec (K.exists_common_number_field c)
  unfold connecting_quotient_map
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have := K.sub_mem_range_of_pullback a _ b _ (hb.trans hs.1.symm) ha hs.2
  have e : (↑(-(⟨(Classical.choose (K.exists_common_number_field c)).1,
      K.mem_stabilizer_ker_of_eq _ _ hs.2⟩ : K.RationalGradedStabilizer.ker) + ⟨a, K.mem_stabilizer_ker_of_eq a b ha⟩) : X) =
      a - (Classical.choose (K.exists_common_number_field c)).1 := by
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    abel
  rw [e]
  exact this

private noncomputable def kernel_range_quotient {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) :
    K.joint_weight_filtration.ker →+ (K.RationalGradedStabilizer.ker ⧸ K.modular_divisibility.range.addSubgroupOf K.RationalGradedStabilizer.ker) :=
  AddMonoidHom.mk' K.connecting_quotient_map (fun c c' => by
    have h1 := Classical.choose_spec (K.exists_common_number_field c)
    have h2 := Classical.choose_spec (K.exists_common_number_field c')
    rw [K.quotient_map_eq_mk (c + c') ((Classical.choose (K.exists_common_number_field c)).1 +
      (Classical.choose (K.exists_common_number_field c')).1)
      ((Classical.choose (K.exists_common_number_field c)).2 + (Classical.choose (K.exists_common_number_field c')).2)
      (by rw [map_add, h1.1, h2.1]; rfl) (by rw [map_add, map_add, h1.2, h2.2])]
    rfl)

private theorem kernel_maps_eq {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) (c : K.joint_weight_filtration.ker) : K.kernel_range_quotient c = K.connecting_quotient_map c := rfl

private noncomputable def delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) :
    (K.joint_weight_filtration.ker ⧸ K.exists_recursive_index_condition.range.addSubgroupOf K.joint_weight_filtration.ker) →+
      (K.RationalGradedStabilizer.ker ⧸ K.modular_divisibility.range.addSubgroupOf K.RationalGradedStabilizer.ker) :=
  QuotientAddGroup.lift _ K.kernel_range_quotient (by
    intro c hc
    rw [AddSubgroup.mem_addSubgroupOf] at hc
    obtain ⟨c', hc'⟩ := hc
    obtain ⟨b', hb'⟩ := K.hg c'
    rw [AddMonoidHom.mem_ker, kernel_maps_eq,
      K.quotient_map_eq_mk c 0 (K.bounded_field_elements_2 b') (by rw [K.coordinate_valuation, hb', hc']) (by rw [map_zero, K.vanishes_on_family])]
    rfl)


private theorem induced_homology_map_mk {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) (x : K.modular_divisibility.ker) :
    K.induced_homology_map (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.modular_kernel_to_pullback x) := rfl

private theorem kernel_quotient_map_mk {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) (x : K.PB.ker) :
    K.kernel_quotient_map (QuotientAddGroup.mk x) = QuotientAddGroup.mk (K.pullback_kernel_to_joint x) := rfl

private theorem delta_mk {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) (c : K.joint_weight_filtration.ker) :
    K.delta (QuotientAddGroup.mk c) = K.connecting_quotient_map c := rfl

private theorem exact_induced_kernel_quotient {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) : Function.Exact K.induced_homology_map K.kernel_quotient_map := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    rw [kernel_quotient_map_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨c', hc'⟩ := h
    have nor_101 : K.exists_recursive_index_condition c' = K.g (x : Y) := hc'
    obtain ⟨b', hb'⟩ := K.hg c'
    have h0 : K.g ((x : Y) - K.bounded_field_elements_2 b') = 0 := by rw [map_sub, K.coordinate_valuation, hb', nor_101, sub_self]
    obtain ⟨a, ha⟩ := (K.hfg _).mp h0
    have hPa : K.modular_divisibility a = 0 := K.hf (by
      rw [K.semiring_polynomial, ha, map_sub, K.vanishes_on_family, AddMonoidHom.mem_ker.mp x.2, sub_zero, map_zero])
    refine ⟨QuotientAddGroup.mk ⟨a, hPa⟩, ?_⟩
    rw [induced_homology_map_mk, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    refine ⟨b', ?_⟩
    show K.bounded_field_elements_2 b' = -(K.f a) + (x : Y)
    rw [ha]
    abel
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [induced_homology_map_mk, kernel_quotient_map_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, ?_⟩
    show K.exists_recursive_index_condition 0 = K.g (K.f (a : X))
    rw [map_zero, (K.hfg (K.f (a : X))).mpr ⟨a, rfl⟩]

private theorem exact_kernel_quotient_delta {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) : Function.Exact K.kernel_quotient_map K.delta := by
  intro y
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hs := Classical.choose_spec (K.exists_common_number_field c)
  constructor
  · intro h
    rw [delta_mk, K.quotient_map_eq_mk c _ _ hs.1 hs.2, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at h
    obtain ⟨a'', ha''⟩ := h
    have polynomial_differentiation : K.modular_divisibility a'' = (Classical.choose (K.exists_common_number_field c)).1 := ha''
    have exists_det_difference_representation : (Classical.choose (K.exists_common_number_field c)).2 - K.f a'' ∈ K.PB.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ← K.semiring_polynomial, polynomial_differentiation, hs.2, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨_, exists_det_difference_representation⟩, ?_⟩
    rw [kernel_quotient_map_mk]
    congr 1
    apply Subtype.ext
    show K.g ((Classical.choose (K.exists_common_number_field c)).2 - K.f a'') = c
    rw [map_sub, hs.1, (K.hfg _).mpr ⟨a'', rfl⟩, sub_zero]
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [kernel_quotient_map_mk, delta_mk,
      K.quotient_map_eq_mk _ 0 (b : Y) rfl (by rw [map_zero, AddMonoidHom.mem_ker.mp b.2])]
    rfl

private theorem exact_delta_swap_induced {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (K : BlockMatrixModel X Y Z) : Function.Exact K.delta K.swap.induced_homology_map := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro h
    have h2 := (induced_homology_map_mk K.swap a).symm.trans h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h2
    obtain ⟨b, hb⟩ := h2
    have hb' : K.f (a : X) = K.PB b := hb.symm
    have hc : K.g b ∈ K.joint_weight_filtration.ker := by
      rw [AddMonoidHom.mem_ker, ← K.stable_under_block_det, ← hb', (K.hfg _).mpr ⟨_, rfl⟩]
    refine ⟨QuotientAddGroup.mk ⟨K.g b, hc⟩, ?_⟩
    rw [delta_mk, K.quotient_map_eq_mk _ (a : X) b rfl hb']
  · rintro ⟨z, hz⟩
    rw [← hz]
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hs := Classical.choose_spec (K.exists_common_number_field c)
    rw [delta_mk, K.quotient_map_eq_mk c _ _ hs.1 hs.2]
    refine (induced_homology_map_mk K.swap ⟨(Classical.choose (K.exists_common_number_field c)).1,
      K.mem_stabilizer_ker_of_eq _ _ hs.2⟩).trans ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact ⟨(Classical.choose (K.exists_common_number_field c)).2, hs.2.symm⟩

end BlockMatrixModel

theorem exact_sequence_endomorphism_pow {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (h_loc_21290 : AddMonoid.End B) (h_loc_16842 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = h_loc_21290 (f a)) (h_loc_12568 : ∀ b, g (h_loc_21290 b) = h_loc_16842 (g b))
    (hA : σA ^ n = 1) (hB : h_loc_21290 ^ n = 1) (hC : h_loc_16842 ^ n = 1) :
    ∃ (f₀ : integral_differential_tensor_lattice σA n →+ integral_differential_tensor_lattice h_loc_21290 n) (f₁ : integral_differential_tensor_lattice h_loc_21290 n →+ integral_differential_tensor_lattice h_loc_16842 n) (f₂ : integral_differential_tensor_lattice h_loc_16842 n →+ iterate_fixed_points σA n)
      (f₃ : iterate_fixed_points σA n →+ iterate_fixed_points h_loc_21290 n) (f₄ : iterate_fixed_points h_loc_21290 n →+ iterate_fixed_points h_loc_16842 n) (f₅ : iterate_fixed_points h_loc_16842 n →+ integral_differential_tensor_lattice σA n),
      Function.Exact f₀ f₁ ∧ Function.Exact f₁ f₂ ∧ Function.Exact f₂ f₃ ∧
      Function.Exact f₃ f₄ ∧ Function.Exact f₄ f₅ ∧ Function.Exact f₅ f₀ := by
  have hpf : ∀ (i : ℕ) (a : A), f ((σA ^ i) a) = (h_loc_21290 ^ i) (f a) := by
    intro i
    induction i with
    | zero => intro a; rfl
    | succ i ih =>
      intro a
      rw [pow_succ', pow_succ']
      exact (hfσ _).trans (congrArg h_loc_21290 (ih a))
  have hpg : ∀ (i : ℕ) (b : B), g ((h_loc_21290 ^ i) b) = (h_loc_16842 ^ i) (g b) := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ']
      exact (h_loc_12568 _).trans (congrArg h_loc_16842 (ih b))
  have finite_place_sum_of_projective_image : ∀ (m : ℕ) (x : _), f ((∑ i ∈ Finset.range m, σA ^ i) x) =
      (∑ i ∈ Finset.range m, h_loc_21290 ^ i) (f x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero f
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show f ((∑ i ∈ Finset.range m, σA ^ i) x + (σA ^ m) x) =
        (∑ i ∈ Finset.range m, h_loc_21290 ^ i) (f x) + (h_loc_21290 ^ m) (f x)
      rw [map_add, ih, hpf]
  have hsg : ∀ (m : ℕ) (x : _), g ((∑ i ∈ Finset.range m, h_loc_21290 ^ i) x) =
      (∑ i ∈ Finset.range m, h_loc_16842 ^ i) (g x) := by
    intro m
    induction m with
    | zero =>
      intro x
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact map_zero g
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      show g ((∑ i ∈ Finset.range m, h_loc_21290 ^ i) x + (h_loc_21290 ^ m) x) =
        (∑ i ∈ Finset.range m, h_loc_16842 ^ i) (g x) + (h_loc_16842 ^ m) (g x)
      rw [map_add, ih, hpg]
  let K : BlockMatrixModel A B C :=
    { f := f, g := g, hf := hf, hg := hg, hfg := hfg
      modular_divisibility := ((1 - σA : AddMonoid.End A) : A →+ A)
      RationalGradedStabilizer := (endomorphism_power σA n : A →+ A)
      PB := ((1 - h_loc_21290 : AddMonoid.End B) : B →+ B)
      bounded_field_elements_2 := (endomorphism_power h_loc_21290 n : B →+ B)
      joint_weight_filtration := ((1 - h_loc_16842 : AddMonoid.End C) : C →+ C)
      exists_recursive_index_condition := (endomorphism_power h_loc_16842 n : C →+ C)
      semiring_polynomial := fun a => by
        show f (a - σA a) = f a - h_loc_21290 (f a)
        rw [map_sub, hfσ]
      jet_eval := fun a => finite_place_sum_of_projective_image n a
      stable_under_block_det := fun b => by
        show g (b - h_loc_21290 b) = g b - h_loc_16842 (g b)
        rw [map_sub, h_loc_12568]
      coordinate_valuation := fun b => hsg n b
      vanishes_on_family := fun b => norm_range_le_fixed h_loc_21290 n hB ⟨b, rfl⟩
      pullback_eq_zero := fun b => difference_range_le_norm_ker h_loc_21290 n hB ⟨b, rfl⟩ }
  exact ⟨K.induced_homology_map, K.kernel_quotient_map, K.delta, K.swap.induced_homology_map, K.swap.kernel_quotient_map, K.swap.delta, K.exact_induced_kernel_quotient,
    K.exact_kernel_quotient_delta, K.exact_delta_swap_induced, K.swap.exact_induced_kernel_quotient, K.swap.exact_kernel_quotient_delta, K.swap.exact_delta_swap_induced⟩

end FiniteGroupCounting_1

end two_operator_vanishing_principle

end Deduction_1
