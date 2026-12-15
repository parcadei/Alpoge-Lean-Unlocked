module
public import Mathlib

@[expose] public section

namespace w_arith.V.SchemeSetting_1
open Encodable

abbrev Sea_100 : Type := List (Bool × List ℕ)

namespace Sea_100
def val {R : Type} [CommRing R] (x : ℕ → R) (p : Sea_100) : R :=
  (p.map fun m => (if m.1 then -1 else 1) * (m.2.map x).prod).sum
def fg_adjoin_and_is_transcendence_basis (p q : Sea_100) : Sea_100 := p ++ q.map fun m => (!m.1, m.2)
def mul (p q : Sea_100) : Sea_100 := p.flatMap fun m => q.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2)
def derivation_complexity_bound (l : ℕ) (p : Sea_100) : Sea_100 := p.flatMap fun m => List.replicate (m.2.count l) (m.1, m.2.erase l)
def dot_singleton_coordinate (p q : List Sea_100) : Sea_100 := (List.zipWith mul p q).flatten
def search_accepts (p : Sea_100) : Bool := p.all fun m =>
  p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2
def search_test (a : ℕ) (L : List ℕ) (p : Sea_100) : Bool := p.all fun m => m.2.all fun i => i < a || L.contains i
def search_accepts_1 (a : ℕ) (p : Sea_100) : Bool := p.search_test a [] && !p.search_accepts
def monic_of_monic_specializations (N : ℕ) (w : List Sea_100) : Sea_100 := (false, List.replicate w.length N) ::
  w.zipIdx.flatMap fun c => c.1.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate c.2 N)
end Sea_100

abbrev height_space : Type := List ℕ × List ℕ × List Sea_100 × List (List Sea_100) × List (ℕ × ℕ × ℕ)

namespace height_space
variable (C : height_space)
def exists_finite_bihomogeneous_relations : List ℕ := C.1 ++ C.2.1
def affine_chart_of_stalk_condition (a N : ℕ) : Bool := C.1.length + a == N && C.2.2.1.length == C.2.1.length &&
  C.2.2.2.1.length == C.2.1.length && C.2.2.2.2.length == N + 1 && C.exists_finite_bihomogeneous_relations.all (fun i => N < i && C.exists_finite_bihomogeneous_relations.count i == 1) &&
  C.2.2.1.all (Sea_100.search_test a C.exists_finite_bihomogeneous_relations) && C.2.2.2.1.all (fun c => c.all (Sea_100.search_test a C.exists_finite_bihomogeneous_relations)) &&
  C.2.2.2.2.all fun t => C.exists_finite_bihomogeneous_relations.contains t.1 && C.exists_finite_bihomogeneous_relations.contains t.2.1 && C.exists_finite_bihomogeneous_relations.contains t.2.2
def height_search_procedures : List Sea_100 := C.exists_finite_bihomogeneous_relations.map (fun i => [(false, [i, i + 1]), (true, [])]) ++ C.2.2.1 ++
  (C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
    (Sea_100.dot_singleton_coordinate (C.2.1.map fun l => r.1.derivation_complexity_bound l) c.1).fg_adjoin_and_is_transcendence_basis (if r.2 = c.2 then [(false, [])] else [])) ++
  C.2.2.2.2.zipIdx.map fun t => [(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])]
end height_space

abbrev height_data : Type := Sea_100 × List (Sea_100 × Sea_100) × List height_space × List (Sea_100 × Sea_100) × List (Sea_100 × List Sea_100)

namespace height_data
variable (P : height_data)
def equations (N : ℕ) : List Sea_100 := P.1 :: P.2.1.zipIdx.map fun d => (d.1.1.mul [(false, [N + 1 + d.2])]).fg_adjoin_and_is_transcendence_basis d.1.2
def residue_subset_pairs : List (List ℕ) := (P.2.2.1.map fun C => C.exists_finite_bihomogeneous_relations.map (· + 1)).sections
def height_search_procedures : List Sea_100 := P.2.2.1.flatMap height_space.height_search_procedures ++ P.2.2.2.1.map fun c => c.1.fg_adjoin_and_is_transcendence_basis c.2
def check (a N : ℕ) : Bool := P.1.search_test (N + 1) [] && P.2.1.all (fun d => d.1.search_accepts_1 N && d.2.search_test (N + 1) []) &&
  P.2.2.1.all (·.affine_chart_of_stalk_condition a N) && P.2.2.2.1.length == P.residue_subset_pairs.length &&
  (P.2.2.2.1.zip P.residue_subset_pairs).all (fun c => c.1.1.search_accepts_1 a && c.1.2.search_test a c.2 && c.1.2.all fun m => m.2.any (a ≤ ·)) &&
  P.2.2.2.2.length == P.height_search_procedures.length && (P.2.2.2.2.zip P.height_search_procedures).all fun q =>
    q.1.1.search_accepts_1 N && ((q.1.1.mul q.2).fg_adjoin_and_is_transcendence_basis (Sea_100.dot_singleton_coordinate q.1.2 (P.equations N))).search_accepts
end height_data

def check_height_data (i : ℕ × ℕ × List Sea_100) (c : List height_data) : Bool :=
  ((Sea_100.monic_of_monic_specializations (i.1 + i.2.1) i.2.2).fg_adjoin_and_is_transcendence_basis (c.foldr (fun P q => P.1.mul q) [(false, [])])).search_accepts &&
    c.all (·.check i.1 (i.1 + i.2.1))
def height_index_test (i c : ℕ) : Bool :=
  (decode i : Option (ℕ × ℕ × List Sea_100)).all fun i => (decode₂ (List height_data) c).any (check_height_data i)
def exists_passing_height_index_test : Prop := ∀ i, ∃ c, height_index_test i c = true
def degree_bound_of_bombieri_lang_height_condition (h : exists_passing_height_index_test) (g : ℕ) : ℕ := ∑ i ∈ Finset.range (g + 1), Nat.find (h i)

def bombieri_lang_height_bound_2 : Prop := ∀ p q : Sea_100, let ev := Sea_100.val (MvPolynomial.X : ℕ → MvPolynomial ℕ ℤ)
  ev (p ++ q) = ev p + ev q ∧ ev (p.fg_adjoin_and_is_transcendence_basis q) = ev p - ev q ∧ ev (p.mul q) = ev p * ev q ∧
    (∀ l, ev (p.derivation_complexity_bound l) = MvPolynomial.pderiv l (ev p)) ∧ (p.search_accepts = true ↔ ev p = 0) ∧
    (∀ (R : Type) [CommRing R] (x : ℕ → R), p.val x = MvPolynomial.aeval x (ev p)) ∧
    ∀ f : MvPolynomial ℕ ℤ, ∃ r : Sea_100, ev r = f ∧ r.length = ∑ m ∈ f.support, (f.coeff m).natAbs ∧
      ∀ m ∈ r, (m.2 : Multiset ℕ).toFinsupp ∈ f.support
def primrec_height_index_test : Prop := Primrec₂ height_index_test
def height_bound_condition_2 : Prop := primrec_height_index_test → ∀ h, Computable (degree_bound_of_bombieri_lang_height_condition h)

end w_arith.V.SchemeSetting_1
