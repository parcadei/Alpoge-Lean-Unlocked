module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M30984
public import P.TendstoOfFlatValuationTransfer_M89363
import P.AevalPreservesCongruence_M00706
import P.IsAlgebraicOfPolynomialRelation_M18057

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ}

theorem update_fixes_hyperplane [Fact p.Prime] (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence (update_index_pair a u) (hyp 1 a) = hyp 1 a :=
  map_eq_of_mem_iff fun v => by simp [mem_hyp_one_iff_1, transvection_apply_1]

theorem update_erase (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : update_index_pair a (u.erase a) = update_index_pair a u :=
  Subtype.ext (LinearEquiv.ext fun v => by simp [transvection_apply_1])

structure IsLieEquationProjection (π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m) : Prop where
  idem : ∀ v, π (π v) = π v
  nonproportional_of_distinct_unit_residues : ∀ᶠ l in atTop, π (lie_preservation_equations l) = lie_preservation_equations l
  centre : π (lie_preservation_equations 0) = lie_preservation_equations 0
  coord : ∀ v, π v 0 = v 0

namespace IsLieEquationProjection
variable {π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} (h : IsLieEquationProjection π)
include h

theorem sub_projection_mem_ker (v : weighted_polynomial_submodule_of_lattice_pairs p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem is_compl_step_of_mass_zero : IsCompl (LinearMap.ker π) (LinearMap.range π) :=
  (LinearMap.IsIdempotentElem.isCompl (LinearMap.ext h.idem)).symm

theorem finite_index_range : FiniteIndexStabilizerSubgroup (LinearMap.range π) := h.nonproportional_of_distinct_unit_residues.mono fun _ hl => ⟨_, hl⟩

theorem ker_projection_fg : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.nonproportional_of_distinct_unit_residues
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub (LinearMap.ext h.idem),
    LinearMap.range_eq_map,
    ← Finsupp.basisSingleOne.span_eq, Submodule.map_span, ← Set.range_comp]
  refine Submodule.fg_span ((((Set.finite_Iio d).image fun l => (1 - π) (lie_preservation_equations l)).insert 0).subset ?_)
  rintro _ ⟨l, rfl⟩
  rcases lt_or_ge l d with hl | hl
  · exact Or.inr ⟨l, hl, rfl⟩
  · exact Or.inl (show lie_preservation_equations l - π (lie_preservation_equations l) = 0 from sub_eq_zero.2 (hd l hl).symm)

theorem eval_zero_of_mem_ker {v : weighted_polynomial_submodule_of_lattice_pairs p m} (wed_100 : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord, LinearMap.mem_ker.1 wed_100, Finsupp.zero_apply]

private theorem ker_le_hyperplane : LinearMap.ker π ≤ hyp 1 0 := fun _ wed_100 => mem_hyp_one_iff_1.2 (h.eval_zero_of_mem_ker wed_100)

theorem map_erase_zero (v : weighted_polynomial_submodule_of_lattice_pairs p m) : π (lie_preservation_equations 0 + v.erase 0) = lie_preservation_equations 0 + (π v).erase 0 := by
  have e (w : weighted_polynomial_submodule_of_lattice_pairs p m) : w.erase 0 = w - w 0 • lie_preservation_equations 0 := by
    rw [Finsupp.smul_single_one]
    exact eq_sub_of_add_eq' (Finsupp.single_add_erase 0 w)
  rw [e, e, map_add, map_sub, map_smul, h.centre, h.coord]

theorem sup_kernel_projection_eq (x : weighted_polynomial_submodule_of_lattice_pairs p m) : map_aeval_eq_zero_of_ker_le x ⊔ LinearMap.ker π = map_aeval_eq_zero_of_ker_le (π x) ⊔ LinearMap.ker π := by
  have k := h.sub_projection_mem_ker x
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [Submodule.span_singleton_le_iff_mem]
  · simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self (π x)) k
  · simpa using Submodule.sub_mem_sup (Submodule.mem_span_singleton_self x) k

theorem chart_disjoint_of_le_hyperplane {x : weighted_polynomial_submodule_of_lattice_pairs p m} (hx : x 0 = 1) : Disjoint (map_aeval_eq_zero_of_ker_le x) (LinearMap.ker π) := by
  rw [Submodule.disjoint_def]
  rintro _ hy hk
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have := h.eval_zero_of_mem_ker hk
  simp_all
end IsLieEquationProjection

theorem exists_nodup_relation_lift {β : Type} (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × β)) :
    ∃ π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m, IsLieEquationProjection π ∧ ∃ z : List ((weighted_polynomial_submodule_of_lattice_pairs p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧
        ∀ q ∈ z, q.2 ≠ 0 ∧ π (lie_preservation_equations q.2) = q.1.1.erase 0 := by
  obtain ⟨d, d0, lt⟩ : ∃ d, 0 < d ∧ ∀ q ∈ 𝔴, ∀ j ∈ q.1.support, j < d :=
    ⟨(𝔴.map fun q => q.1.support.sup id).sum + 1, Nat.succ_pos _, fun q hq j hj => Nat.lt_succ_of_le
      ((Finset.le_sup (f := id) hj).trans (List.le_sum_of_mem (List.mem_map_of_mem hq)))⟩
  let f : ℕ → weighted_polynomial_submodule_of_lattice_pairs p m := fun k =>
    if h : d ≤ k ∧ k - d < 𝔴.length then (𝔴[k - d]'h.2).1.erase 0 else lie_preservation_equations k
  let π := Finsupp.linearCombination (ZMod (p ^ (m + 1))) f
  have h_loc_7544 (k : ℕ) : π (lie_preservation_equations k) = f k := by simp [π]
  have fix (v : weighted_polynomial_submodule_of_lattice_pairs p m) (wed_100 : ∀ j ∈ v.support, j < d) : π v = v := by
    conv_rhs => rw [← v.sum_single]
    exact Finsupp.sum_congr fun j hj => by simp [f, (wed_100 j hj).not_ge]
  have cases (k : ℕ) (c : d ≤ k ∧ k - d < 𝔴.length) : f k = (𝔴[k - d]'c.2).1.erase 0 :=
    dite_eq_left c
  have idem (k : ℕ) : π (π (lie_preservation_equations k)) = π (lie_preservation_equations k) := by
    rw [h_loc_7544]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c]
      refine fix _ fun j hj => lt _ (List.getElem_mem c.2) j ?_
      rw [Finsupp.support_erase] at hj
      exact Finset.mem_of_mem_erase hj
    · rw [show f k = lie_preservation_equations k from dite_eq_right c, h_loc_7544, show f k = lie_preservation_equations k from dite_eq_right c]
  have coord (k : ℕ) : π (lie_preservation_equations k) 0 = lie_preservation_equations k 0 := by
    rw [h_loc_7544]
    by_cases c : d ≤ k ∧ k - d < 𝔴.length
    · rw [cases k c, Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · rw [show f k = lie_preservation_equations k from dite_eq_right c]
  have one_sub_idempotent : π ∘ₗ π = π := Finsupp.lhom_ext' fun k => LinearMap.ext_ring (idem k)
  have coord' : Finsupp.lapply 0 ∘ₗ π = Finsupp.lapply 0 :=
    Finsupp.lhom_ext' fun k => LinearMap.ext_ring (coord k)
  refine ⟨π, ⟨LinearMap.congr_fun one_sub_idempotent,
    eventually_atTop.2 ⟨d + 𝔴.length, fun l hl => (h_loc_7544 l).trans (dite_eq_right (by omega))⟩,
    (h_loc_7544 0).trans (dite_eq_right (by omega)), LinearMap.congr_fun coord'⟩,
    𝔴.zipIdx d, List.zipIdx_map_fst .., ?_, fun q hq => ?_⟩
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hq
    exact ⟨by omega, (h_loc_7544 _).trans ((cases _ ⟨h1, by omega⟩).trans (by rw [h3]))⟩

theorem exists_perm_of_map_perm {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  rintro z rfl
  obtain ⟨z', e, hz⟩ := (congrFun₂ (List.eq_map_comp_perm f) l' z).mpr h.symm
  exact ⟨z', hz.symm, e.symm⟩

namespace Sig_100
variable {K : Type} [Field K] {M : Fin_101.{0} K} {n : Sig_100 M} {u u₀ v v₀ : (Moc_101 M)ˣ}
def valuation_unit_comparison_1 (n : Sig_100 M) (u u₀ : (Moc_101 M)ˣ) : Prop := n.transfer_compatible u.1 u₀.1 ∧ n.transfer_compatible u⁻¹.1 u₀⁻¹.1
theorem valuation_unit_comparison_1.tendsto_of_flat_valuation_transfer : n.valuation_unit_comparison_1 1 1 := ⟨.tendsto_of_flat_valuation_transfer, .tendsto_of_flat_valuation_transfer⟩
theorem valuation_unit_comparison_1.exi_104 (h : n.valuation_unit_comparison_1 u u₀) : n.valuation_unit_comparison_1 u⁻¹ u₀⁻¹ := ⟨h.2, by simpa only [inv_inv] using h.1⟩
theorem valuation_unit_comparison_1.mul (h : n.valuation_unit_comparison_1 u u₀) (h' : n.valuation_unit_comparison_1 v v₀) : n.valuation_unit_comparison_1 (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, h'.2.mul h.2⟩
end Sig_100

namespace EquivariantPrimeFamily
variable [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem level_set_update_zero (v : weighted_polynomial_submodule_of_lattice_pairs p m) : X.translate_level_set (update_index_pair 0 v) (X.padic_value_prime_zpow 0) = X.arithmetic_function_family_of_intertwining v := by
  rw [← transport_zero, X.translate_transport_eq (update_fixes_hyperplane 0 v) (update_basis_eq_add_erase 0 v), Finsupp.erase_zero, map_zero,
    add_zero]

theorem transport_chart_eq (v : weighted_polynomial_submodule_of_lattice_pairs p m) : X.a (update_index_pair 0 v) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0)) = (X.arithmetic_function_family_of_intertwining v).up := by
  rw [X.smul_zeta_eq _ (.inl (Submodule.fg_span_singleton _)), linearized_chart_equivariant, update_basis_eq_add_erase]
  rfl

theorem erase_zero_invariant (D : ℕ) (𝔴 : List (weighted_polynomial_submodule_of_lattice_pairs p m × padic_matrix_set_transform p)) :
    X.exists_uniform_valuation_bound_of_is_algebraic D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.exists_uniform_valuation_bound_of_is_algebraic D 𝔴 := by
  simp [exists_uniform_valuation_bound_of_is_algebraic, exists_simultaneous_valuation_decomposition, recursive_weight_bound, update_erase, Function.comp_def]

variable {π : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m} (h : IsLieEquationProjection π)
def signed_level_set_realization_2 : Sig_100 Ω := X.weighted_monomial_mem h.ker_projection_fg h.finite_index_range h.is_compl_step_of_mass_zero

theorem transport_measure_comparison (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (X.signed_level_set_realization_2 h).measure_comparison_1 (X.arithmetic_function_family_of_intertwining v).up (X.arithmetic_function_family_of_intertwining (π v)).up := by
  have one (w : weighted_polynomial_submodule_of_lattice_pairs p m) : (lie_preservation_equations 0 + w.erase 0 : weighted_polynomial_submodule_of_lattice_pairs p m) 0 = 1 := by simp
  have ad (w : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_bound_condition (map_aeval_eq_zero_of_ker_le w) := .inl (Submodule.fg_span_singleton w)
  have e := h.map_erase_zero v
  refine .measure_of_add_eq (X.weighted_matrix_condition_of_sup_decomposition _ _ _ (ad _) ?_)
    ((X.chart_theta_level_eq (one v)).trans (X.chart_theta_level_eq (one _)).symm) ?_
  · have hN : map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 + (π v).erase 0) ≤ LinearMap.range π :=
      (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, e⟩
    rw [inf_eq_left.2 hN, sup_eq_right.2 inf_le_left]
  · change X.ζ (map_aeval_eq_zero_of_ker_le _) ⊞₂ X.ζ (LinearMap.ker π) = X.ζ (map_aeval_eq_zero_of_ker_le _) ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.chart_map_add (ad _) (.inl h.ker_projection_fg) (h.chart_disjoint_of_le_hyperplane (one v)),
      ← X.chart_map_add (ad _) (.inl h.ker_projection_fg) (h.chart_disjoint_of_le_hyperplane (one _)), h.sup_kernel_projection_eq, e]

theorem projection_measure (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (X.signed_level_set_realization_2 h).measure_comparison_1 (X.arithmetic_function_family_of_intertwining v).exi_145 (X.arithmetic_function_family_of_intertwining (π v)).exi_145 := by
  refine .prime_condition_of_weighted_matrix (X.weighted_matrix_condition_of_sup_decomposition _ _ _ (.inr ((eventually_gt_atTop 0).mono fun _ hl =>
    mem_hyp_one_iff_1.2 (Finsupp.single_eq_of_ne (by omega)))) ?_)
  rw [inf_eq_right.2 h.ker_le_hyperplane, inf_comm, ← sup_inf_assoc_of_le _ h.ker_le_hyperplane,
    h.is_compl_step_of_mass_zero.sup_eq_top, top_inf_eq]

theorem transport_projection_comparison (v : weighted_polynomial_submodule_of_lattice_pairs p m) (f : ℝ → padic_matrix_set_transform p) : (X.signed_level_set_realization_2 h).transfer_compatible ((X.arithmetic_function_family_of_intertwining v).fif_100 f) ((X.arithmetic_function_family_of_intertwining (π v)).fif_100 f) :=
by
  have k : (X.arithmetic_function_family_of_intertwining v).weighted_witt_matrix_condition (X.signed_level_set_realization_2 h).up := X.weighted_matrix_condition_of_transport v (.inl h.ker_projection_fg) h.ker_le_hyperplane
  exact Sig_100.transfer_compatible.fif_100 k (X.transport_measure_comparison h v) (X.projection_measure h v) f

theorem transport_torsion_comparison (v : weighted_polynomial_submodule_of_lattice_pairs p m) (D : ℕ) (t : (padic_matrix_set_transform p)ˣ) :
    (X.signed_level_set_realization_2 h).valuation_unit_comparison_1 ((X.arithmetic_function_family_of_intertwining v).tor p D t) ((X.arithmetic_function_family_of_intertwining (π v)).tor p D t) := by
  rw [Sig_100.valuation_unit_comparison_1, ← map_inv, ← map_inv, Sig_100.tor_fst, Sig_100.tor_fst, Sig_100.tor_fst, Sig_100.tor_fst]
  exact ⟨X.transport_projection_comparison h v _, X.transport_projection_comparison h v _⟩
end EquivariantPrimeFamily

end Ari_102.Pri_101
