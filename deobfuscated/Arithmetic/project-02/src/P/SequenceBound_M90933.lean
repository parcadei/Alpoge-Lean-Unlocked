module
public import P.Specialise_M96793
public import P.Sized_M66245
public import P.InvariantSiegelFamily_M34407

@[expose] public section

namespace Corollaries_1.GeneratedCotangent_1.EffectiveForm_1

def joint_bound (m m' : ℕ) : ℕ := max m ((m' + 1) ^ (m' + 1))

def sequence_bound_2 (w : ℕ → ℕ) (m : ℕ) : ℕ := joint_bound m (w m)

end Corollaries_1.GeneratedCotangent_1.EffectiveForm_1
