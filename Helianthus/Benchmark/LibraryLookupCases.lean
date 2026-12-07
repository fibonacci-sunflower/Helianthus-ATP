namespace Helianthus.LibraryLookupCases

def Known : Prop := True
def Other : Prop := False

theorem untagged : Known := trivial

attribute [irreducible] Known Other

end Helianthus.LibraryLookupCases
