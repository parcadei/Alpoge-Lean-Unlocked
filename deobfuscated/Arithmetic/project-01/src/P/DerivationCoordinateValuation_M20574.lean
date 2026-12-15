import P.ExistsExponentialCountingParameters_M13872
import P.InterleaveOdd_M32893
import P.ExistsApproxOfDecompositionInvariant_M33318

set_option autoImplicit false
namespace estimate_le_of_index_le.FiniteCoding
open estimate_le_of_index_le.ConvexCoordinateChart estimate_le_of_index_le.ConvexCoordinateChart.period_endomorphism_algebra

theorem encode_list_le_top (b : ℕ) : ∀ l : List ℤ, (∀ x ∈ l, cd x < b) → Encodable.encode l ≤ FiniteCoding.top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [Encodable.encode_list_cons, List.length_cons, FiniteCoding.top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (pair_lt_pair_of_lt_of_le (h x List.mem_cons_self) (encode_list_le_top b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem ex_le_exp_mul {Γ : BoundedCoefficientFamily} {N : Γ.α → ℕ} (hN : GeometricallyPrimeLinearPresentation Γ N) (P : Γ.α → ℕ → Prop) (h : DefinableFormula (Γ.reindex_sigma_of_admissible fun _ => ℕ) fun z => P z.1 z.2) : DefinableFormula Γ fun a => ∃ n ≤ N a, P a n := by
  obtain ⟨g, hg, e⟩ := hN
  obtain ⟨R, r, q⟩ := h
  refine ⟨_, Γ.L.not _ (Γ.L.exists_uniform_lattice_bound_1 _ _ (Γ.L.not _ r) (Primrec.succ.comp hg)), fun a => ⟨fun ⟨n, l, p⟩ H => H n (Nat.lt_succ_of_le (l.trans_eq (e a))) ((q ⟨a, n⟩).1 p),
    fun H => not_not.1 fun c => H fun n l p => c ⟨n, (Nat.le_of_lt_succ l).trans_eq (e a).symm, (q ⟨a, n⟩).2 p⟩⟩⟩

theorem derivation_coordinate_valuation : estimate_le_of_index_le.ConvexCoordinateChart.bounded_integer_quantification_condition := by
  intro Γ ι _ _ T N hN
  refine ⟨ex_le_exp_mul hN, fun P h => ?_⟩
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨g, hg, e⟩ := hN
  have u1 : ∀ x y : ℕ, (x.pair y).unpair.1 = x := fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have mem_subfield_of_algebraic_sequence : ∀ x y : ℕ, (x.pair y).unpair.2 = y := fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  have h_loc_3189 : ∀ x y z : ℕ, x = ((x.pair y).pair z).unpair.1.unpair.1 := fun x y z => by rw [u1, u1]
  have h_loc_20994 : ∀ x y z : ℕ, y = ((x.pair y).pair z).unpair.1.unpair.2 := fun x y z => by rw [u1, mem_subfield_of_algebraic_sequence]
  have T' : SelfAdjointLieProjection (Γ.reindex_sigma_of_admissible fun _ => ℕ) fun z => ι z.1 := ⟨fun k => b k.unpair.1, fun k => m k.unpair.1, hb.comp primrec_unpair_fst, hm.comp (primrec_unpair_fst.comp Primrec.fst) Primrec.snd, fun z => by
    have := H z.1
    rw [← u1 (Γ.enc z.1) z.2] at this
    exact this⟩
  have n1 : IsHypersurfacePresentation ((Γ.reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun z => ι z.1) fun w => derivation_eq_on_transcendence_basis w.1.2 w.2 := ⟨_, primrec_encode_int_list_get_default (primrec_unpair_snd.comp primrec_unpair_fst) primrec_unpair_snd, fun w =>
    congrArg₂ (fun x y => Encodable.encode ((Denumerable.ofNat (List ℤ) x).getD y 0)) (h_loc_20994 _ _ _) (mem_subfield_of_algebraic_sequence _ _).symm⟩
  have power_growth_estimate_of_le_pow : GeometricallyPrimeLinearPresentation ((Γ.reindex_sigma_of_admissible fun _ => ℕ).reindex_sigma_of_admissible fun z => ι z.1) fun w => N w.1.1 := ⟨_, hg.comp (primrec_unpair_fst.comp primrec_unpair_fst), fun w => (e _).trans (congrArg g (h_loc_3189 _ _ _))⟩
  have polynomial_bound_by_sixth_power := realization_of_primrec_relation (nat_abs_presentation_of_hypersurface n1) power_growth_estimate_of_le_pow (· ≤ ·) Primrec.nat_le
  obtain ⟨q, hq, s⟩ := realization_forall T' (fun z i => (derivation_eq_on_transcendence_basis z.2 i).natAbs ≤ N z.1) polynomial_bound_by_sixth_power
  refine definable_formula_congr (ex_le_exp_mul (N := fun a => FiniteCoding.top (2 * g (Γ.enc a) + 1) (b (Γ.enc a))) ⟨_, primrec_top.comp (primrec_two_mul_add_one hg) hb, fun _ => rfl⟩
    (fun a A => (∀ i : ι a, (derivation_eq_on_transcendence_basis A i).natAbs ≤ N a) ∧ P a (derivation_eq_on_transcendence_basis A)) (definable_formula_and ⟨_, Γ.L.nat q hq, s⟩ h)) fun a => ⟨fun ⟨c, l, p⟩ => ?_, fun ⟨A, _, p⟩ => ⟨_, p⟩⟩
  have d : derivation_eq_on_transcendence_basis (Encodable.encode ((List.range (b (Γ.enc a))).map (Function.extend cd c 0))) = c := funext fun i => by
    have z : ∀ l : List ℤ, Denumerable.ofNat (List ℤ) (Encodable.encode l) = l := fun l => Denumerable.ofNat_encode l
    rw [derivation_eq_on_transcendence_basis, z, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ((H a).1 i), Option.map_some, Option.getD_some, inj.extend_apply]
  refine ⟨_, (encode_list_le_top (2 * g (Γ.enc a) + 1) ((List.range (b (Γ.enc a))).map (Function.extend cd c 0)) fun x hx => ?_).trans_eq
    (congrArg _ ((List.length_map _).trans List.length_range)), (congrArg (fun c : ι a → ℤ => (∀ i, (c i).natAbs ≤ N a) ∧ P a c) d).mpr ⟨l, p⟩⟩
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  have : (Function.extend cd c 0 n).natAbs ≤ g (Γ.enc a) := by
    by_cases z : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := z
      rw [inj.extend_apply]
      exact (l i).trans_eq (e a)
    · rw [Function.extend_apply' _ _ _ z]
      exact Nat.zero_le _
  rw [symmetric_form_basis_extension] at this
  omega
end estimate_le_of_index_le.FiniteCoding
