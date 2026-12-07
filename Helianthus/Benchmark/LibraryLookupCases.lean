namespace Helianthus.LibraryLookupCases

def Known : Prop := True
def Other : Prop := False

theorem untagged : Known := trivial

def UnderBound (n : Nat) : Prop := n < 10

theorem underBound {n : Nat} (bound : n < 10) : UnderBound n := bound

attribute [irreducible] Known Other UnderBound

end Helianthus.LibraryLookupCases
