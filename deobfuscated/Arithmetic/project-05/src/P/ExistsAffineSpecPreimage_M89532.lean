module
public import P.LocalValuationCondition_M30898
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AlgebraicGeometry w_arith.V.SchemeSetting_1 ProperIntegralVariety

namespace modular_independence_reduction_2
variable {k : Type} [Field k] {V : ProperIntegralVariety k}

def canonical_local_model : V.local_model := fun _ _ _ => 0

theorem exists_affine_spec_preimage (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem mem_top_stalk_iff_formal_relation (x : V.X) (f : V.K) : f ∈ point_function_set (⊤ : V.X.IdealSheafData) x ↔ formal_series_relation x f := by
  constructor
  · rintro ⟨U, hx, a, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hxU, a, rfl⟩ := V.X.presheaf.exists_germ_eq s
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := V.X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    refine ⟨⟨W, hW⟩, hxW, V.X.presheaf.map (CategoryTheory.homOfLE (show W ≤ U from hWU)).op a, by simp, ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]

theorem one_regular_on_affine_open (U : V.X.affineOpens) :
    regular_on_affine_open (⊤ : V.X.IdealSheafData) U fun _ : Fin 1 => (1 : V.K) := by
  intro x _ f
  rw [mem_top_stalk_iff_formal_relation]
  constructor
  · exact fun hf => ⟨fun _ => f, fun _ => hf, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc 0

theorem top_sheaf_divisor_place_condition (hPL : AbsoluteValueExtensionLaws) (hCE : affine_generators_exist) :
    divisor_place_condition (⊤ : V.X.IdealSheafData) (canonical_local_model (V := V)) := by
  intro x
  obtain ⟨U, hxU⟩ := exists_affine_spec_preimage x
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨x, hxU⟩
  refine ⟨U, 1, fun _ => 1, s, t, hxU, one_regular_on_affine_open U, ht, fun N => ⟨N, fun F _ _ _ P w _ _ _ => ?_⟩⟩
  have wed_100 : P.value_1 1 = 1 := by
    rw [← map_one (algebraMap (V.X.presheaf.stalk P.pt) V.K), P.homogeneous_coeff_scalar_tower, map_one]
  have hn : w.norm 1 = 1 := by
    have hm := ((hPL F).1 w 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hPL F).1 w 1 1).2.2.2.1.1 h)
    rw [mul_one] at hm
    exact (mul_left_cancel₀ h0 (by rw [mul_one, ← hm])).symm
  simp only [canonical_local_model, Pi.zero_apply, wed_100, hn, ciSup_const, Real.log_one, add_zero, abs_zero]
  exact Real.log_nonneg ((hPL F).2.1 w N N).1

end modular_independence_reduction_2

open modular_independence_reduction_2 in
theorem modular_independence_reduction_holds : modular_independence_reduction_2 := by
  intro hPL hCE h_mem_97 k _ _ V K A p Y c hK hA hY r ε hε
  obtain ⟨Z, int_109, h_loc_3471⟩ := h_mem_97 k V K A p Y (fun _ => ⊤) c hK hA hY r ε hε
  refine ⟨Z, int_109, fun h_loc_24946 legendre_parameter prime_exponent h_loc_4966 h_loc_10252 h_loc_2689 => ?_⟩
  obtain ⟨C, hC⟩ := h_loc_3471 h_loc_24946 legendre_parameter prime_exponent (fun _ => canonical_local_model) h_loc_4966 h_loc_10252 h_loc_2689 fun _ => top_sheaf_divisor_place_condition hPL hCE
  refine ⟨C, fun F _ _ _ hr P hP T j => ?_⟩
  simpa [canonical_local_model] using hC F hr P hP T j

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
