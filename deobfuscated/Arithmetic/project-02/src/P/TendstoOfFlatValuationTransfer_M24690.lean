module

public import P.PolynomialExpressionBoundMapOfMonomial_M92575
import P.OtherChartLeHyperplane_M83263

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ) {ι : Type}

namespace EquivariantPrimeFamily
def Over (𝒩 : Set (WeightedIrreducibilityBounds p m)) (x : Ω.F) : Prop :=
  ∀ (M : Fin_101.{0} (padic_matrix_set_transform p)) (Φ : Ω.toint_102.Hom M.toint_102) (h : Fin_101.is_measure_preserving Φ) (n : Sig_100 M),
    (∀ N ∈ 𝒩, n.weighted_witt_matrix_condition (induced_element_map h (X.ζ N))) → n.weighted_witt_matrix_condition (induced_element_map h x)
def admissible_valuation_transfer (𝒩 : Set (WeightedIrreducibilityBounds p m)) (φ : Moc_101 Ω) : Prop :=
  ∀ (M : Fin_101.{0} (padic_matrix_set_transform p)) (Φ : Ω.toint_102.Hom M.toint_102) (h : Fin_101.is_measure_preserving Φ) (n : Sig_100 M),
    (∀ N ∈ 𝒩, n.weighted_witt_matrix_condition (induced_element_map h (X.ζ N))) → n.com_120 (loc_106 Φ φ)
variable {X} {𝒩 h_arg_9523 : Set (WeightedIrreducibilityBounds p m)} {x y : Ω.F} {φ ψ : Moc_101 Ω} {c : ℝ}
theorem Over.zeta {N : WeightedIrreducibilityBounds p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hn => hn N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ l n hn => by
  rw [induced_element_map, Fin_101.map_binary_sum]
  exact n.adj_100.weighted_matrix_condition_add_2 (h M Φ l n hn) (h' M Φ l n hn)
theorem Over.exists_bounded_local_ideal_expansion : X.Over 𝒩 0 := fun M Φ l n _ => by
  rw [induced_element_map, Fin_101.cone_map_zero, ← MetricCone.nnreal_zero_smul n.up]
  exact n.adj_100.weighted_matrix_condition_smul_2 n.adj_100.weighted_matrix_condition_self 0
theorem Over.exists_adjoin_coeffs_of_valuation_cover {u : (Moc_101 Ω)ˣ} (hu : X.admissible_valuation_transfer 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (unit_action_hom u • x) :=
  fun M Φ l n hn => by
    rw [induced_map_units_smul]
    exact Sig_100.com_120.the_104 (hu M Φ l n hn) (h M Φ l n hn)
theorem admissible_valuation_transfer.tendsto_of_flat_valuation_transfer : X.admissible_valuation_transfer 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem admissible_valuation_transfer.mul (h : X.admissible_valuation_transfer 𝒩 φ) (h' : X.admissible_valuation_transfer 𝒩 ψ) : X.admissible_valuation_transfer 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem admissible_valuation_transfer.exi_104 {u : (Moc_101 Ω)ˣ} (h : X.admissible_valuation_transfer 𝒩 u.1) : X.admissible_valuation_transfer 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => Sig_100.com_120.exi_104 (u := Units.map (loc_106 Φ).toMonoidHom u) (h M Φ l n hn)
theorem admissible_valuation_transfer.fif_100 {N : Sig_100 Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.exi_145) (f : ℝ → padic_matrix_set_transform p) : X.admissible_valuation_transfer 𝒩 (N.fif_100 f) :=
  fun M Φ l n hn => by
    rw [N.fil_100 l]
    exact Sig_100.compatible_weighted_locus (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
private theorem box_up_add (k k' : ℕ →₀ ℤ) : (X.sq_box_card_le_pow (k + k')).up = (X.sq_box_card_le_pow k).up ⊞₂ (X.sq_box_card_le_pow k').up := by
  have add : polynomial_expression_bound_map_of_monomials (k + k') = polynomial_expression_bound_map_of_monomials k + polynomial_expression_bound_map_of_monomials k' := funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add, add_mul]
  refine .trans (congrArg X.C.norm_kronecker_eq_mul ?_) (X.C.second_derivative_add _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
private theorem box_zero_up_1 : (X.sq_box_card_le_pow 0).up = 0 := by
  refine .trans (congrArg X.C.norm_kronecker_eq_mul ?_) X.C.zero_backward_orbit
  have zero : polynomial_expression_bound_map_of_monomials 0 = 0 := funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.C.ν).symm))
private theorem box_neg_up_eq_down (k : ℕ →₀ ℤ) : (X.sq_box_card_le_pow (-k)).up = (X.sq_box_card_le_pow k).exi_145 := by rw [character_neg]; rfl
private def irreducibility_relation_subgroup (X : EquivariantPrimeFamily m Ω κ) (𝒩 : Set (WeightedIrreducibilityBounds p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.sq_box_card_le_pow k).up ∧ X.Over 𝒩 (X.sq_box_card_le_pow (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, box_zero_up_1]; exact ⟨.exists_bounded_local_ideal_expansion, .exists_bounded_local_ideal_expansion⟩
  add_mem' h h' := by rw [Set.mem_ofPred_eq, neg_add, box_up_add, box_up_add]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem box_over {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → map_aeval_eq_zero_of_ker_le (lie_preservation_equations l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.sq_box_card_le_pow k).up ∧ X.Over 𝒩 (X.sq_box_card_le_pow k).exi_145 := by
  rw [← box_neg_up_eq_down]
  change k ∈ irreducibility_relation_subgroup X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line, off⟩ := h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (irreducibility_relation_subgroup X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.padic_value_prime_zpow_up l ▸ Over.zeta line
  · rw [box_neg_up_eq_down]
    exact X.prime_power_component_eq_zeta l ▸ Over.zeta off

private theorem fiber_weighted_matrix_condition (X : EquivariantPrimeFamily m Ω κ) (g : fib_100 p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : Fin_101.{0} (padic_matrix_set_transform p)) (Φ : Ω.toint_102.Hom M.toint_102) (h : Fin_101.is_measure_preserving Φ) (n : Sig_100 M),
      (∀ N ∈ {N | fiber_irreducibility_condition g l N}, n.weighted_witt_matrix_condition (induced_element_map h (X.ζ N))) ∧
      ∀ {N : WeightedIrreducibilityBounds p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | fiber_irreducibility_condition g l N} x → n.weighted_witt_matrix_condition (induced_element_map h (x ⊞₂ X.ζ N)) ∧
        induced_element_map h (x ⊞₂ X.ζ (N ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j)) = induced_element_map h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, h, o, adj_100, the_104⟩ := X.matrix_map_mul_1 g l j hj
  let n : Sig_100 M := ⟨induced_element_map h (X.ζ (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j)), o, adj_100⟩
  have off : ∀ N ∈ {N | fiber_irreducibility_condition g l N}, n.weighted_witt_matrix_condition (induced_element_map h (X.ζ N)) := fun N hN => the_104 N (.inr hN)
  refine ⟨M, Φ, h, n, off, fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.chart_map_add (.inl hN) (.inl (homogeneous_base_change_fg _ _)) (PrimeIdealTheory_1.disjoint_base_change hN' j)]
  simp only [induced_element_map, Fin_101.map_binary_sum]
  exact (n.adj_100.independent_sum_assoc (hx M Φ h n off) (off N (.inl ⟨hN, hN'⟩))).symm
section ThetaAdditionLaw
variable {g : fib_100 p m} {l j : ℕ} (hj : j ≤ m + 1) {N : WeightedIrreducibilityBounds p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | fiber_irreducibility_condition g l N} x) (hy : X.Over {N | fiber_irreducibility_condition g l N} y)
include hj hN hN' hx hy
theorem square_corner_bounds_translate (h : SquareCornerBounds (x ⊞₂ X.ζ (N ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j)) (y ⊞₂ X.ζ (N ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j)) c) :
    SquareCornerBounds (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, eta_100, n, -, add⟩ := fiber_weighted_matrix_condition X g l hj
  rw [← square_corner_bounds_map_iff eta_100, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (square_corner_bounds_map_iff eta_100).1 (h.presentation_support_restriction n.adj_100 (add hN hN' hx).1 (add hN hN' hy).1)
theorem matrix_norm_scaling_translate (hφ : X.admissible_valuation_transfer {N | fiber_irreducibility_condition g l N} φ)
    (h : MatrixNormScaling φ (x ⊞₂ X.ζ (N ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j)) (y ⊞₂ X.ζ (N ⊔ homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j)) c) :
    MatrixNormScaling φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, eta_100, n, off, add⟩ := fiber_weighted_matrix_condition X g l hj
  rw [← matrix_norm_scaling_induced_iff eta_100, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (matrix_norm_scaling_induced_iff eta_100).1
    (h.presentation_support_restriction n.adj_100 (add hN hN' hx).1 (add hN hN' hy).1 (Sig_100.exi_121.1 (hφ M Φ eta_100 n off)).2)
end ThetaAdditionLaw
theorem zeta_sup_base_change (g : fib_100 p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | fiber_irreducibility_condition g l N} x) (hy : ∀ l ∈ s, X.Over {N | fiber_irreducibility_condition g l N} y)
    (h : SquareCornerBounds (x ⊞₂ X.ζ (⨆ l ∈ s, homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) (j l))) (y ⊞₂ X.ζ (⨆ l ∈ s, homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) (j l))) c) :
    SquareCornerBounds x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.exists_bihomogeneous_coordinates.bot] using h
  | insert l s hl ih =>
    have mem := Finset.mem_insert_self l s
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (square_corner_bounds_translate (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => homogeneous_base_change_fg _ _
    · exact iSup₂_le fun a ha => (PrimeIdealTheory_1.gluing_le_chart _ _).trans (PrimeIdealTheory_1.other_chart_le_hyperplane g fun e => hl (e ▸ ha))

variable (X) in
def weighted_support_condition (k : ℕ →₀ ℤ) (B : WeightedIrreducibilityBounds p m) : Prop := signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : Unit) => X.ζ B
namespace weighted_support_condition
variable {k k' : ℕ →₀ ℤ} {B B' : WeightedIrreducibilityBounds p m}
theorem weighted_support_of_integer_weight (h : weighted_bound_condition B) (e : finsupp_integer_weight_compatibility k B) : X.weighted_support_condition k B := signed_level_condition.prime_condition_of_weighted_matrix fun _ _ => X.weighted_matrix_condition_of_integer_weight h e
theorem add (h : X.weighted_support_condition k B) (h' : X.weighted_support_condition k' B) : X.weighted_support_condition (k + k') B := signed_level_condition_add h h'
theorem saturated_cancel_polynomial_smul (e : ℕ) (h : X.weighted_support_condition ((p ^ e : ℤ) • k) B) : X.weighted_support_condition k B := signed_level_box e h
theorem map {g : fib_100 p m} (hg : fiber_exponent_relation g k k') (hB : weighted_bound_condition B) (h : X.weighted_support_condition k B) : X.weighted_support_condition k' (aeval_preserves_congruence g B) := by
  have exists_full_root_presentation := X.signed_level_translate (g := g) h
  simp only [X.translate_level_set_eq hg, X.smul_zeta_eq g hB] at exists_full_root_presentation
  exact exists_full_root_presentation
theorem ana_100 (hB : weighted_bound_condition B) (hB' : weighted_bound_condition B') (d : Disjoint B B') (h : X.weighted_support_condition k B) (h' : X.weighted_support_condition k B') :
    X.weighted_support_condition k (B ⊔ B') := by
  rw [weighted_support_condition, X.chart_map_add hB hB' d]
  exact signed_level_condition.box h h'
private theorem swap {A : WeightedIrreducibilityBounds p m} (n : Sig_100 Ω) (hn : n.up = X.ζ A) (hA : weighted_bound_condition A) (hB : weighted_bound_condition B) (hB' : weighted_bound_condition B')
    (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (the_104 : n.weighted_witt_matrix_condition (X.ζ B')) (up : (X.sq_box_card_le_pow k).weighted_witt_matrix_condition n.up)
    (adjoint_commutator_estimate : n.weighted_witt_matrix_condition (X.sq_box_card_le_pow k).up ∧ n.weighted_witt_matrix_condition (X.sq_box_card_le_pow k).exi_145) (h : X.weighted_support_condition k B) : X.weighted_support_condition k B' := by
  obtain ⟨c, hc⟩ := signed_level_condition.box h (signed_level_condition.prime_condition_of_weighted_matrix fun _ _ => up)
  have scaled_det_eq_of_mem_span : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by rw [hn, X.exists_bihomogeneous_coordinates.mod _ _ hB hA, X.exists_bihomogeneous_coordinates.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => Sig_100.local_approximation_bound.presentation_support_restriction the_104 adjoint_commutator_estimate.1 adjoint_commutator_estimate.2 (scaled_det_eq_of_mem_span ▸ hD i)⟩
private theorem weighted_support_erase {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) (h : X.weighted_support_condition k (B ⊔ B')) :
    X.weighted_support_condition (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := PrimeIdealTheory_1.exists_chart_index line
  have erase : k.erase a = k + Finsupp.single a (-k a) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := h.add (weighted_support_of_integer_weight (.inl (hB.sup (homogeneous_base_change_fg _ _))) (PrimeIdealTheory_1.integer_weight_single off line (-k a)))
  rw [← erase] at hc
  have support_condition := box_over (X := X) (𝒩 := {N | fiber_irreducibility_condition 1 a N}) (k := k.erase a) fun l hl =>
    PrimeIdealTheory_1.fiber_irreducibility_pair fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf eve_101 => ?_⟩
  have h_loc_23192 := matrix_norm_scaling_translate (g := 1) hj hB off .exists_bounded_local_ideal_expansion .exists_bounded_local_ideal_expansion (.fif_100 support_condition.1 support_condition.2 f)
    (by rw [zero_box_add_1]; exact hD i f hf eve_101)
  simpa only [zero_box_add_1] using h_loc_23192
theorem proj (hB : B.FG) (a : ℕ) (h : X.weighted_support_condition k B) : X.weighted_support_condition (k.erase a) (B.map (proj_comp_smul_add a)) := by
  have line : (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a) : WeightedIrreducibilityBounds p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) ⊓ hyp 1 a).FG := fg_of_le_1 (hB.sup line) inf_le_left
  have adm : weighted_bound_condition ((B ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) ⊓ hyp 1 a ⊔ B ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) := .inl (fg.sup (fg_of_le_1 hB inf_le_left))
  rw [PrimeIdealTheory_1.projection_eq_sup_inf]
  refine weighted_support_erase fg inf_le_right (B' := B ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) inf_le_right ?_
  exact swap (X.padic_value_prime_zpow a) (X.padic_value_prime_zpow_up a) (.inl line) (.inl hB) adm (PrimeIdealTheory_1.adic_subobject_compatibility (PrimeIdealTheory_1.linearized_chart_is_compl a) B)
    (PrimeIdealTheory_1.normalized_quadratic_identity (PrimeIdealTheory_1.linearized_chart_is_compl a) B) (X.weighted_matrix_condition_of_integer_weight adm (PrimeIdealTheory_1.integer_weight_single inf_le_right inf_le_right 1))
    (X.weighted_matrix_conditions k _).1 (X.weighted_matrix_conditions _ k) h
theorem log_quadratic_bound (hB : B.FG) (a : ℕ) (h : X.weighted_support_condition k B) : X.weighted_support_condition (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := fg_of_le_1 hB inf_le_left
  have adm : weighted_bound_condition (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) :=
    .inl (fg.sup (fg_of_le_1 (Submodule.fg_span_singleton _) inf_le_right))
  refine weighted_support_erase fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) inf_le_right ?_
  refine swap (X.padic_value_prime_zpow a).exi_106 (X.prime_power_component_eq_zeta a) (.inr (hyp_satisfies_condition 1 a)) (.inl hB) adm ?_ ?_
    (X.weighted_matrix_condition_of_integer_weight adm (PrimeIdealTheory_1.integer_weight_single inf_le_right inf_le_right 1)).symm (X.weighted_matrix_conditions k _).2
    ⟨(X.weighted_matrix_conditions _ k).1.symm, (X.weighted_matrix_conditions _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact PrimeIdealTheory_1.adic_subobject_compatibility (PrimeIdealTheory_1.linearized_chart_is_compl a).symm B
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact PrimeIdealTheory_1.normalized_quadratic_identity (PrimeIdealTheory_1.linearized_chart_is_compl a).symm B
theorem pro_100 (h : X.weighted_support_condition k B) (ι : Type) : signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : ι) => X.ζ B := h.comp fun _ _ => ()
end weighted_support_condition
end EquivariantPrimeFamily

end Ari_102.Pri_101
