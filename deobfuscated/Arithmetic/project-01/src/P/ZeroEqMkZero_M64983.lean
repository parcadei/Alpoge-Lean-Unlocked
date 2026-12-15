module
public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

@[ext]
private structure RingElementPair (p : ℕ) {K : Type} [CommRing K] (ε : K) where
  fst : K
  snd : K

namespace RingElementPair

variable {p : ℕ} {K : Type} [CommRing K] {ε : K}

private instance : Zero (RingElementPair p ε) := ⟨⟨0, 0⟩⟩

private instance : One (RingElementPair p ε) := ⟨⟨1, 0⟩⟩

private instance : Add (RingElementPair p ε) :=
  ⟨fun v w => ⟨v.fst + w.fst, v.snd + w.snd - ε * compare_local_sections p v.fst w.fst⟩⟩

private instance : Neg (RingElementPair p ε) :=
  ⟨fun v => ⟨-v.fst, -v.snd + ε * compare_local_sections p v.fst (-v.fst)⟩⟩

private instance : Mul (RingElementPair p ε) :=
  ⟨fun v w => ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩⟩

private theorem zero_eq_mk_zero : (0 : RingElementPair p ε) = ⟨0, 0⟩ := rfl

private theorem ring_element_pair_one : (1 : RingElementPair p ε) = ⟨1, 0⟩ := rfl

private theorem counting_parameters_add (v w : RingElementPair p ε) :
    v + w = ⟨v.fst + w.fst, v.snd + w.snd - ε * compare_local_sections p v.fst w.fst⟩ := rfl

private theorem neg_ring_element_pair (v : RingElementPair p ε) :
    -v = ⟨-v.fst, -v.snd + ε * compare_local_sections p v.fst (-v.fst)⟩ := rfl

private theorem ring_element_pair_mul (v w : RingElementPair p ε) :
    v * w = ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩ := rfl

private abbrev ring_element_pair_comm_ring [hp : Fact p.Prime] [CharP K p] (h : polynomial_atlas_index_condition) :
    CommRing (RingElementPair p ε) :=
  CommRing.ofMinimalAxioms
    (fun u v w => by
      ext
      · simp only [counting_parameters_add]; ring
      · simp only [counting_parameters_add]
        linear_combination (-ε) * (h p hp.out K u.fst v.fst w.fst).2.1)
    (fun v => by ext <;> simp [zero_eq_mk_zero, counting_parameters_add, compare_local_sections_zero_left])
    (fun v => by
      ext
      · simp [neg_ring_element_pair, counting_parameters_add, zero_eq_mk_zero]
      · simp only [neg_ring_element_pair, counting_parameters_add, zero_eq_mk_zero]
        rw [(h p hp.out K (-v.fst) v.fst 0).1]; ring)
    (fun u v w => by ext <;> simp only [ring_element_pair_mul] <;> ring)
    (fun v w => by ext <;> simp only [ring_element_pair_mul] <;> ring)
    (fun v => by ext <;> simp [ring_element_pair_one, ring_element_pair_mul])
    (fun u v w => by
      ext
      · simp only [counting_parameters_add, ring_element_pair_mul]; ring
      · simp only [counting_parameters_add, ring_element_pair_mul]
        rw [add_pow_char, (h p hp.out K v.fst w.fst u.fst).2.2]; ring)

end RingElementPair

theorem polynomial_estimate_holds : polynomial_relation_condition_6 := by
  intro h p _ K _ _ ε
  let := RingElementPair.ring_element_pair_comm_ring (ε := ε) h
  refine ⟨RingElementPair p ε, inferInstance,
    { toFun := RingElementPair.fst, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }, RingElementPair.snd, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun v w hvw => RingElementPair.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw),
    fun x => ⟨⟨x.1, x.2⟩, rfl⟩⟩

end w_arith.AbelianHeights_1.valuation_level_condition
